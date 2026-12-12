module

public import Mettapedia.GSLT.Memo.Recursion
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SearchSpace

/-!
# Admission with multiplicities: serving whole bags over a region of a search space

A search space (`Search.Space`) unfolds each state into an ordered list of alternatives, answers or states; the
multiplicity of an answer is the number of its addresses (`Space.multiplicity`). This is the observation of PeTTa
and HE: a call returns a bag of answers.

## The bag of a terminating space is a recursion

When no state descends forever (`Terminates`), the bag of an item is the value of a `Memo.Recursion`
(`bagRecursion`, `bag`): an answer is itself, a state is the sum of its alternatives' bags (`bag_inl`,
`bag_inr`). Its counts are the space's multiplicities (`count_bag`), and a bounded run that finishes reports it
(`bag_eq_of_finished`). Tabling a state's bag by the state, as `SearchTabling.runMemo` does, is the general
recursion with a table (`Memo.Recursion.evalWith_eq`).

## Serving bags over a region

A region of a space marks call states with a key, and resumes a call with each answer of the call
(`SpaceRegion`). The served space unfolds a call whose key has an entry into the resumptions of the entry's
answers, in order and with multiplicity (`SpaceRegion.serve`). A region is admitted with bags `F`
(`SpaceRegion.Admitted`) when

* **frame**: the bag of a call is the bag of its resumptions, over the answers `F` of its key, with multiplicity;
* **descent**: each resumption lies strictly below the call.

**Serving a sound table, holding the whole bag of each key, changes no bag** (`bag_serve_eq`), and the served
space terminates (`serve_terminates`).

**Sequential contexts discharge the frame law** (`SeqFrame.admitted`): when a state holding a term in a context
unfolds exactly as the term does, each answer resuming the context, the bag of the state is the bind of the term's
bag (`SeqFrame.bag_plug`). Purity is not enough for bags: a context that steps beside the call multiplies the
interleavings, and a served call has one.

## Examples and controls

Monotone lattice walks from `(2, 2)`, as the grid walks of the repro: six walks (`walks_bag`).

* **positive**: a table holding the whole bag of `(1, 1)` serves six (`walks_served_bag`), here with a context
  that branches twice after the walk: twelve (`twice_served_bag`, against `twice_bag`);
* **a table of sets loses multiplicity**: the same table holding one answer for `(1, 1)` serves four walks, and
  eight in the context (`walks_set_table_loses`, `twice_set_table_loses`);
* **a single cached answer loses answers**: a coin with two answers, served one (`coin_single_answer_loses`);
* **purity is not enough for bags**: a context that steps beside the call doubles the completions, the served call
  has one; the frame law fails (`interleaving_breaks`). The set observation admits the same region
  (`Memo.Interleave.served_results_eq`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Memo.Bags

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search
open Mettapedia.GSLT.Dynamics.MemoizationObserver

universe u v w uK uC uT

/-! ## Programs summing calls -/

/-- **A program that calls each item of a list and sums the answers.** -/
def sumCalls {X : Type u} {M : Type v} [AddCommMonoid M] : M → List X → Calls X M M
  | acc, [] => .pure acc
  | acc, y :: ys => .call y fun m => sumCalls (acc + m) ys

theorem sumCalls_run {X : Type u} {M : Type v} [AddCommMonoid M] (f : X → M) :
    ∀ (acc : M) (l : List X), (sumCalls acc l).run f = acc + (l.map f).sum
  | acc, [] => by simp [sumCalls, Calls.run]
  | acc, y :: ys => by
      show (sumCalls (acc + f y) ys).run f = _
      rw [sumCalls_run f (acc + f y) ys, List.map_cons, List.sum_cons, add_assoc]

theorem sumCalls_trace {X : Type u} {M : Type v} [AddCommMonoid M] (f : X → M) :
    ∀ (acc : M) (l : List X), (sumCalls acc l).trace f = l
  | acc, [] => rfl
  | acc, y :: ys => by
      show y :: (sumCalls (acc + f y) ys).trace f = y :: ys
      rw [sumCalls_trace f (acc + f y) ys]

theorem sumCalls_within {X : Type u} {M : Type v} [AddCommMonoid M] (P : X → Prop) :
    ∀ (acc : M) (l : List X), (∀ y ∈ l, P y) → (sumCalls acc l).Within P
  | acc, [], _ => .pure _
  | acc, y :: ys, h => .call (h y (by simp)) fun m =>
      sumCalls_within P (acc + m) ys fun z member => h z (by simp [member])

/-! ## The bag of a terminating space -/

variable {σ : Type u} {α : Type v} (S : Space σ α)

/-- `y` is an alternative of the state `x`. -/
def Below (y x : α ⊕ σ) : Prop := ∃ s, x = .inr s ∧ y ∈ S.unfold s

/-- **A terminating space**: no state descends forever through its alternatives. -/
def Terminates : Prop := WellFounded fun t s : σ => (.inr t : α ⊕ σ) ∈ S.unfold s

variable {S}

theorem wellFounded_below (term : Terminates S) : WellFounded (Below S) := by
  have answer : ∀ a : α, Acc (Below S) (.inl a) := fun a => Acc.intro _ fun y ⟨s, same, _⟩ => by cases same
  refine ⟨fun x => ?_⟩
  rcases x with a | s
  · exact answer a
  · refine term.induction (C := fun s => Acc (Below S) (.inr s)) s ?_
    intro s ih
    refine Acc.intro _ fun y ⟨s', same, member⟩ => ?_
    cases same
    rcases y with a | t
    · exact answer a
    · exact ih t member

variable (S)

/-- **The bag of a terminating space, as a recursion**: an answer is itself; a state sums its alternatives. -/
def bagRecursion (term : Terminates S) : Recursion (α ⊕ σ) (Multiset α) where
  below := Below S
  wf := wellFounded_below term
  body
    | .inl a => .pure {a}
    | .inr s => sumCalls 0 (S.unfold s)
  decreasing
    | .inl _ => .pure _
    | .inr s => sumCalls_within _ 0 _ fun _ member => ⟨s, rfl, member⟩

/-- **The bag of answers** of an item of a terminating space. -/
noncomputable def bag (term : Terminates S) : α ⊕ σ → Multiset α := (bagRecursion S term).eval

variable {S}

theorem bag_inl (term : Terminates S) (a : α) : bag S term (.inl a) = {a} := by
  rw [bag, Recursion.eval_eq]; rfl

theorem bag_inr (term : Terminates S) (s : σ) : bag S term (.inr s) = ((S.unfold s).map (bag S term)).sum := by
  rw [bag, Recursion.eval_eq]
  show (sumCalls 0 (S.unfold s)).run _ = _
  rw [sumCalls_run, zero_add]

/-- **The bag is the unique solution of its equations.** -/
theorem bag_unique (term : Terminates S) (g : α ⊕ σ → Multiset α) (onAnswer : ∀ a, g (.inl a) = {a})
    (onState : ∀ s, g (.inr s) = ((S.unfold s).map g).sum) : g = bag S term := by
  apply Recursion.eval_unique
  rintro (a | s)
  · exact onAnswer a
  · show g (.inr s) = (sumCalls 0 (S.unfold s)).run g
    rw [sumCalls_run, zero_add, onState]

/-- Finished runs stay as they are at larger budgets. -/
theorem approx_eq_of_finished {n m : ℕ} {x : α ⊕ σ} (le : n ≤ m) (finished : (S.approx n x).status = .finished) :
    S.approx m x = S.approx n x := by
  unfold Space.approx at finished ⊢
  rw [S.run_eq_of_finished le (by simpa using finished)]

/-- A common budget at which every item of a list has finished with its bag. -/
theorem common_finished (term : Terminates S) :
    ∀ l : List (α ⊕ σ), (∀ y ∈ l, ∃ N, S.approx N y = ⟨bag S term y, .finished⟩) →
      ∃ N, ∀ y ∈ l, S.approx N y = ⟨bag S term y, .finished⟩
  | [], _ => ⟨0, fun _ member => absurd member List.not_mem_nil⟩
  | y :: ys, h => by
      obtain ⟨N, here⟩ := h y (by simp)
      obtain ⟨M, rest⟩ := common_finished term ys fun z member => h z (by simp [member])
      refine ⟨max N M, fun z member => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · rw [approx_eq_of_finished (le_max_left N M) (by rw [here]), here]
      · rw [approx_eq_of_finished (le_max_right N M) (by rw [rest z member]), rest z member]

/-- **A terminating space's bounded run finishes with its bag.** -/
theorem approx_eq_bag (term : Terminates S) (x : α ⊕ σ) : ∃ N, S.approx N x = ⟨bag S term x, .finished⟩ := by
  refine (wellFounded_below term).induction (C := fun x => ∃ N, S.approx N x = ⟨bag S term x, .finished⟩) x ?_
  rintro (a | s) ih
  · exact ⟨0, by rw [S.approx_inl, bag_inl]; rfl⟩
  · obtain ⟨N, all⟩ := common_finished term (S.unfold s) fun y member => ih y ⟨s, rfl, member⟩
    refine ⟨N + 1, ?_⟩
    rw [S.approx_succ, List.map_congr_left all, bag_inr]
    ext1
    · rw [Outcome.list_sum_answers, List.map_map]; rfl
    · exact (Outcome.list_sum_status_eq_finished_iff _).mpr fun o member => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp member; rfl

/-- **A finished bounded run reports the bag.** -/
theorem bag_eq_of_finished (term : Terminates S) {n : ℕ} {x : α ⊕ σ} (finished : (S.approx n x).status = .finished) :
    bag S term x = (S.approx n x).answers := by
  obtain ⟨N, exact⟩ := approx_eq_bag term x
  have bigger := approx_eq_of_finished (le_max_left n N) finished
  rw [approx_eq_of_finished (le_max_right n N) (by rw [exact]), exact] at bigger
  rw [← bigger]

/-- **The bag counts the space's multiplicities.** -/
theorem count_bag [DecidableEq α] (term : Terminates S) (x : α ⊕ σ) (a : α) :
    ((bag S term x).count a : ℕ∞) = S.multiplicity x a := by
  obtain ⟨N, exact⟩ := approx_eq_bag term x
  have finished : (S.run N x).status = .finished := by
    have := congrArg Outcome.status exact
    simpa [Space.approx] using this
  rw [← S.count_approx_eq_of_finished finished a, exact]

/-- An element of a sum of bags is in one of them. -/
theorem mem_list_sum {γ : Type w} {δ : Type uK} {b : δ} (l : List γ) (f : γ → Multiset δ)
    (member : b ∈ (l.map f).sum) : ∃ y ∈ l, b ∈ f y := by
  induction l with
  | nil => simp at member
  | cons y l ih =>
      rw [List.map_cons, List.sum_cons, Multiset.mem_add] at member
      rcases member with here | there
      · exact ⟨y, by simp, here⟩
      · obtain ⟨z, zIn, inside⟩ := ih there
        exact ⟨z, by simp [zIn], inside⟩

/-- Answers of a state lie strictly below it. -/
theorem transGen_of_mem_bag (term : Terminates S) {b : α} :
    ∀ x : α ⊕ σ, b ∈ bag S term x → x = .inl b ∨ Relation.TransGen (Below S) (.inl b) x := by
  intro x
  refine (wellFounded_below term).induction
    (C := fun x => b ∈ bag S term x → x = .inl b ∨ Relation.TransGen (Below S) (.inl b) x) x ?_
  rintro (a | s) ih member
  · rw [bag_inl, Multiset.mem_singleton] at member
    left; rw [member]
  · right
    rw [bag_inr] at member
    obtain ⟨y, yIn, inside⟩ := mem_list_sum _ _ member
    rcases ih y ⟨s, rfl, yIn⟩ inside with rfl | trans
    · exact .single ⟨s, rfl, yIn⟩
    · exact .tail trans ⟨s, rfl, yIn⟩

/-! ## Regions of a space -/

/-- `(l : Multiset).bind` is the sum of the list's images. -/
theorem coe_bind_eq_sum {β : Type w} {γ : Type uK} (l : List β) (f : β → Multiset γ) :
    (l : Multiset β).bind f = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons b l ih => rw [← Multiset.cons_coe, Multiset.cons_bind, ih, List.map_cons, List.sum_cons]

/-- **A region of a space**: the key of a call state, and the item a call resumes into with each answer. -/
structure SpaceRegion (σ : Type u) (α : Type v) (K : Type uK) (β : Type w) where
  call? : σ → Option K
  resume : σ → β → α ⊕ σ

namespace SpaceRegion

variable {K : Type uK} {β : Type w} (ρ : SpaceRegion σ α K β)

/-- **The served space**: a call whose key has an entry unfolds into the resumptions of the entry's answers, in
order and with multiplicity. -/
def serve (S : Space σ α) (memo : K → Option (List β)) : Space σ α where
  unfold s := match ρ.call? s with
    | some k => match memo k with
      | some entry => entry.map (ρ.resume s)
      | none => S.unfold s
    | none => S.unfold s

/-- **An admitted region**: the bag of a call is the bag of its resumptions over the answers of its key, and each
resumption lies strictly below the call. -/
structure Admitted (S : Space σ α) (term : Terminates S) (F : K → Multiset β) : Prop where
  frame : ∀ s k, ρ.call? s = some k → bag S term (.inr s) = (F k).bind fun b => bag S term (ρ.resume s b)
  descends : ∀ s k b, ρ.call? s = some k → b ∈ F k → Relation.TransGen (Below S) (ρ.resume s b) (.inr s)

/-- **A sound table** holds the whole bag of each key, with multiplicity. -/
def SoundTable (memo : K → Option (List β)) (F : K → Multiset β) : Prop :=
  ∀ k entry, memo k = some entry → (entry : Multiset β) = F k

variable {ρ}

theorem serve_unfold_cases (memo : K → Option (List β)) (s : σ) :
    (∃ k entry, ρ.call? s = some k ∧ memo k = some entry ∧ (ρ.serve S memo).unfold s = entry.map (ρ.resume s)) ∨
      (ρ.serve S memo).unfold s = S.unfold s := by
  cases hk : ρ.call? s with
  | none => right; simp only [serve, hk]
  | some k =>
      cases hm : memo k with
      | none => right; simp only [serve, hk, hm]
      | some entry => left; exact ⟨k, entry, rfl, hm, by simp only [serve, hk, hm]⟩

/-- **The served space terminates.** -/
theorem serve_terminates {term : Terminates S} {F : K → Multiset β} (admitted : ρ.Admitted S term F)
    {memo : K → Option (List β)} (sound : SoundTable memo F) : Terminates (ρ.serve S memo) := by
  have wf : WellFounded fun t s : σ => Relation.TransGen (Below S) (.inr t) (.inr s) :=
    InvImage.wf (fun s : σ => (.inr s : α ⊕ σ)) (wellFounded_below term).transGen
  refine Subrelation.wf (fun {t s} child => ?_) wf
  rcases serve_unfold_cases memo s with ⟨k, entry, call, found, unfolds⟩ | unfolds
  · rw [unfolds] at child
    obtain ⟨b, member, same⟩ := List.mem_map.mp child
    rw [← same]
    refine admitted.descends s k b call ?_
    rw [← sound k entry found]
    exact Multiset.mem_coe.mpr member
  · rw [unfolds] at child
    exact .single ⟨s, rfl, child⟩

/-- **Serving a sound table over an admitted region changes no bag.** -/
theorem bag_serve_eq {term : Terminates S} {F : K → Multiset β} (admitted : ρ.Admitted S term F)
    {memo : K → Option (List β)} (sound : SoundTable memo F) :
    bag (ρ.serve S memo) (serve_terminates admitted sound) = bag S term := by
  symm
  apply bag_unique
  · exact bag_inl term
  · intro s
    rcases serve_unfold_cases memo s with ⟨k, entry, call, found, unfolds⟩ | unfolds
    · rw [unfolds, admitted.frame s k call, ← sound k entry found, coe_bind_eq_sum, List.map_map]
      rfl
    · rw [unfolds, bag_inr]

end SpaceRegion

/-! ## Sequential contexts -/

/-- **A sequential frame**: a state holding a term in a context unfolds exactly as the term does in its own space,
each answer of the term resuming the context. -/
structure SeqFrame (S : Space σ α) (C : Type uC) {T : Type uT} {β : Type w} (I : Space T β) where
  plug : C → T → σ
  resume : C → β → α ⊕ σ
  sequential : ∀ c t, S.unfold (plug c t) = (I.unfold t).map (Sum.elim (resume c) fun t' => .inr (plug c t'))

namespace SeqFrame

variable {C : Type uC} {T : Type uT} {β : Type w} {I : Space T β} (Φ : SeqFrame S C I)

/-- An item of the term's space, in the context. -/
def lift (c : C) : β ⊕ T → α ⊕ σ := Sum.elim (Φ.resume c) fun t => .inr (Φ.plug c t)

theorem sum_bind {γ : Type uK} {δ : Type w} (l : List γ) (h : γ → Multiset δ) (f : δ → Multiset α) :
    ((l.map h).sum).bind f = (l.map fun y => (h y).bind f).sum := by
  induction l with
  | nil => simp
  | cons y l ih => simp [Multiset.add_bind, ih]

/-- **The bag of a term in a sequential context is the bind of the term's bag.** -/
theorem bag_lift (termS : Terminates S) (termI : Terminates I) (c : C) (y : β ⊕ T) :
    bag S termS (Φ.lift c y) = (bag I termI y).bind fun b => bag S termS (Φ.resume c b) := by
  refine (wellFounded_below termI).induction (C := fun y =>
    bag S termS (Φ.lift c y) = (bag I termI y).bind fun b => bag S termS (Φ.resume c b)) y ?_
  rintro (b | t) ih
  · rw [bag_inl, Multiset.singleton_bind]; rfl
  · show bag S termS (.inr (Φ.plug c t)) = _
    rw [bag_inr, Φ.sequential, bag_inr, sum_bind, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun y member => ?_)
    exact ih y ⟨t, rfl, member⟩

theorem bag_plug (termS : Terminates S) (termI : Terminates I) (c : C) (t : T) :
    bag S termS (.inr (Φ.plug c t)) = (bag I termI (.inr t)).bind fun b => bag S termS (Φ.resume c b) :=
  Φ.bag_lift termS termI c (.inr t)

/-- Each resumption with an answer of the term lies strictly below the state. -/
theorem descends (termI : Terminates I) (c : C) {b : β} :
    ∀ y : β ⊕ T, b ∈ bag I termI y → y = .inl b ∨ Relation.TransGen (Below S) (Φ.resume c b) (Φ.lift c y) := by
  intro y
  refine (wellFounded_below termI).induction (C := fun y => b ∈ bag I termI y →
    y = .inl b ∨ Relation.TransGen (Below S) (Φ.resume c b) (Φ.lift c y)) y ?_
  rintro (a | t) ih member
  · rw [bag_inl, Multiset.mem_singleton] at member
    left; rw [member]
  · right
    rw [bag_inr] at member
    obtain ⟨y, yIn, inside⟩ := mem_list_sum _ _ member
    have child : Below S (Φ.lift c y) (Φ.lift c (.inr t)) :=
      ⟨Φ.plug c t, rfl, by rw [Φ.sequential]; exact List.mem_map_of_mem yIn⟩
    rcases ih y ⟨t, rfl, yIn⟩ inside with rfl | trans
    · exact .single child
    · exact .tail trans child

/-- **A sequential frame admits its region of calls**, with the bag of each call's term, when that bag is a
function of the key. -/
theorem admitted {K : Type uK} (termS : Terminates S) (termI : Terminates I) (ρ : SpaceRegion σ α K β)
    (F : K → Multiset β)
    (decomposes : ∀ s k, ρ.call? s = some k →
      ∃ c t, s = Φ.plug c t ∧ F k = bag I termI (.inr t) ∧ ρ.resume s = Φ.resume c) :
    ρ.Admitted S termS F where
  frame s k call := by
    obtain ⟨c, t, rfl, keyed, resumes⟩ := decomposes s k call
    rw [keyed, resumes]
    exact Φ.bag_plug termS termI c t
  descends s k b call member := by
    obtain ⟨c, t, rfl, keyed, resumes⟩ := decomposes s k call
    rw [keyed] at member
    rw [resumes]
    rcases Φ.descends termI c (.inr t) member with same | trans
    · cases same
    · exact trans

end SeqFrame

/-! ## Examples: monotone lattice walks -/

/-- **Monotone walks** to the origin: a state is the steps left right and down; the origin answers. -/
def walks : Space (ℕ × ℕ) Unit where
  unfold p :=
    (if p.1 = 0 ∧ p.2 = 0 then [.inl ()] else []) ++ (if 0 < p.1 then [.inr (p.1 - 1, p.2)] else []) ++
      (if 0 < p.2 then [.inr (p.1, p.2 - 1)] else [])

theorem walks_terminates : Terminates walks := by
  refine Subrelation.wf (fun {t s} child => ?_) (measure fun p : ℕ × ℕ => p.1 + p.2).wf
  simp only [walks, List.mem_append, List.mem_ite_nil_right, List.mem_singleton, reduceCtorEq,
    Sum.inr.injEq] at child
  show t.1 + t.2 < s.1 + s.2
  rcases child with ((⟨-, h⟩ | ⟨pos, rfl⟩) | ⟨pos, rfl⟩)
  · cases h
  · simp only; omega
  · simp only; omega

/-- **Six walks from `(2, 2)`.** -/
theorem walks_bag : bag walks walks_terminates (.inr (2, 2)) = Multiset.replicate 6 () := by
  rw [bag_eq_of_finished walks_terminates (x := .inr (2, 2)) (n := 5) (by decide)]
  decide

/-- The region of every walk state, keyed by itself, answering through the walk's own answers. -/
def walkRegion : SpaceRegion (ℕ × ℕ) Unit (ℕ × ℕ) Unit := ⟨some, fun _ b => .inl b⟩

/-- **The region of walk calls is admitted** with each state's own bag: the context is empty. -/
theorem walkRegion_admitted :
    walkRegion.Admitted walks walks_terminates fun p => bag walks walks_terminates (.inr p) := by
  let Φ : SeqFrame walks Unit walks := ⟨fun (_ : Unit) t => t, fun _ b => .inl b, fun _ t => by
    rw [show (Sum.elim (fun b => (.inl b : Unit ⊕ (ℕ × ℕ))) fun t' => .inr t') = id from by
      funext y; cases y <;> rfl, List.map_id]⟩
  exact Φ.admitted walks_terminates walks_terminates walkRegion _ fun s k call => by
    simp only [walkRegion, Option.some.injEq] at call
    subst call
    exact ⟨(), _, rfl, rfl, rfl⟩

/-- The whole bag of `(1, 1)`: two walks. -/
def bagTable : ℕ × ℕ → Option (List Unit) := fun p => if p = (1, 1) then some [(), ()] else none

/-- One answer for `(1, 1)`, as a table of sets keeps it. -/
def setTable : ℕ × ℕ → Option (List Unit) := fun p => if p = (1, 1) then some [()] else none

theorem bagTable_sound : SpaceRegion.SoundTable bagTable fun p => bag walks walks_terminates (.inr p) := by
  intro p entry found
  unfold bagTable at found
  by_cases same : p = (1, 1)
  · simp only [same, ↓reduceIte, Option.some.injEq] at found
    subst found; subst same
    show (([(), ()] : List Unit) : Multiset Unit) = bag walks walks_terminates (.inr (1, 1))
    rw [bag_eq_of_finished walks_terminates (x := .inr (1, 1)) (n := 3) (by decide)]
    decide
  · simp [same] at found

/-- **Positive: the whole bag served, six walks.** -/
theorem walks_served_bag :
    bag (walkRegion.serve walks bagTable) (SpaceRegion.serve_terminates walkRegion_admitted bagTable_sound)
      (.inr (2, 2)) = Multiset.replicate 6 () := by
  rw [SpaceRegion.bag_serve_eq walkRegion_admitted bagTable_sound, walks_bag]

/-- The served space of the set table terminates: it unfolds below the walks. -/
theorem setTable_terminates : Terminates (walkRegion.serve walks setTable) := by
  refine Subrelation.wf (fun {t s} child => ?_) walks_terminates
  simp only [SpaceRegion.serve, walkRegion, setTable] at child
  split_ifs at child with same
  · simp at child
  · exact child

/-- **A table of sets loses multiplicity**: serving one answer for `(1, 1)` gives four walks from `(2, 2)`, not
six. -/
theorem walks_set_table_loses :
    bag (walkRegion.serve walks setTable) setTable_terminates (.inr (2, 2)) = Multiset.replicate 4 () ∧
      bag walks walks_terminates (.inr (2, 2)) = Multiset.replicate 6 () := by
  refine ⟨?_, walks_bag⟩
  rw [bag_eq_of_finished setTable_terminates (x := .inr (2, 2)) (n := 5) (by decide)]
  decide

/-! ## A context that branches twice after the walk -/

/-- A walk in a context that answers twice once the walk arrives. -/
inductive Twice where
  | walk (p : ℕ × ℕ)
  | after

/-- **The walk, then two answers.** -/
def twice : Space Twice Unit where
  unfold
    | .walk p => (walks.unfold p).map (Sum.elim (fun _ => .inr .after) fun p' => .inr (.walk p'))
    | .after => [.inl (), .inl ()]

/-- The walk is a term in the context that branches twice. -/
def twiceFrame : SeqFrame twice Unit walks :=
  ⟨fun (_ : Unit) p => .walk p, fun _ _ => .inr .after, fun _ _ => rfl⟩

/-- A rank that every alternative lowers. -/
def twiceRank : Twice → ℕ
  | .walk p => p.1 + p.2 + 1
  | .after => 0

theorem twice_child_rank {t s : Twice} (child : (.inr t : Unit ⊕ Twice) ∈ twice.unfold s) :
    twiceRank t < twiceRank s := by
  cases s with
  | after => simp [twice] at child
  | walk p =>
      simp only [twice, List.mem_map] at child
      obtain ⟨y, yIn, same⟩ := child
      simp only [walks, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at yIn
      rcases yIn with ((⟨-, rfl⟩ | ⟨pos, rfl⟩) | ⟨pos, rfl⟩)
      · simp only [Sum.elim_inl, Sum.inr.injEq] at same
        subst same
        simp [twiceRank]
      · simp only [Sum.elim_inr, Sum.inr.injEq] at same
        subst same
        simp only [twiceRank]
        omega
      · simp only [Sum.elim_inr, Sum.inr.injEq] at same
        subst same
        simp only [twiceRank]
        omega

theorem twice_terminates : Terminates twice :=
  Subrelation.wf (fun {_ _} child => twice_child_rank child) (measure twiceRank).wf

theorem twice_bag : bag twice twice_terminates (.inr (.walk (2, 2))) = Multiset.replicate 12 () := by
  rw [bag_eq_of_finished twice_terminates (x := .inr (.walk (2, 2))) (n := 6) (by decide)]
  decide

/-- The calls: walks, keyed by their state. -/
def twiceCall : Twice → Option (ℕ × ℕ)
  | .walk p => some p
  | .after => none

/-- The walk calls in the context, keyed by the walk's state, resuming the context. -/
def twiceRegion : SpaceRegion Twice Unit (ℕ × ℕ) Unit := ⟨twiceCall, fun _ _ => .inr .after⟩

theorem twiceRegion_admitted :
    twiceRegion.Admitted twice twice_terminates fun p => bag walks walks_terminates (.inr p) :=
  twiceFrame.admitted twice_terminates walks_terminates twiceRegion _ fun s k call => by
    cases s with
    | after => cases call
    | walk p =>
        simp only [twiceRegion, twiceCall, Option.some.injEq] at call
        subst call
        exact ⟨(), _, rfl, rfl, rfl⟩

/-- **Positive, in a context: twelve answers served.** -/
theorem twice_served_bag :
    bag (twiceRegion.serve twice bagTable) (SpaceRegion.serve_terminates twiceRegion_admitted bagTable_sound)
      (.inr (.walk (2, 2))) = Multiset.replicate 12 () := by
  rw [SpaceRegion.bag_serve_eq twiceRegion_admitted bagTable_sound, twice_bag]

theorem twice_setTable_terminates : Terminates (twiceRegion.serve twice setTable) := by
  refine Subrelation.wf (fun {t s} child => ?_) (measure twiceRank).wf
  show twiceRank t < twiceRank s
  cases s with
  | after => exact twice_child_rank child
  | walk p =>
      simp only [SpaceRegion.serve, twiceRegion, twiceCall, setTable] at child
      split_ifs at child with same
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, Sum.inr.injEq] at child
        subst child
        simp [twiceRank]
      · exact twice_child_rank child

/-- **A table of sets loses multiplicity in the context too**: eight answers, not twelve. -/
theorem twice_set_table_loses :
    bag (twiceRegion.serve twice setTable) twice_setTable_terminates (.inr (.walk (2, 2))) =
      Multiset.replicate 8 () := by
  rw [bag_eq_of_finished twice_setTable_terminates (x := .inr (.walk (2, 2))) (n := 6) (by decide)]
  decide

/-! ## A single cached answer -/

/-- A coin: one state with two answers. -/
def coin : Space Unit Bool where
  unfold _ := [.inl true, .inl false]

theorem coin_terminates : Terminates coin :=
  Subrelation.wf (fun {_ _} child => by simp [coin] at child) (measure fun (_ : Unit) => 0).wf

/-- The coin as a call, keyed by itself. -/
def coinRegion : SpaceRegion Unit Bool Unit Bool := ⟨some, fun _ b => .inl b⟩

/-- The first answer only. -/
def firstAnswer : Unit → Option (List Bool) := fun _ => some [true]

theorem firstAnswer_terminates : Terminates (coinRegion.serve coin firstAnswer) :=
  Subrelation.wf (fun {_ _} child => by simp [SpaceRegion.serve, coinRegion, firstAnswer] at child)
    (measure fun (_ : Unit) => 0).wf

/-- **A single cached answer loses answers**: the coin has two, the served coin one. -/
theorem coin_single_answer_loses :
    bag (coinRegion.serve coin firstAnswer) firstAnswer_terminates (.inr ()) = {true} ∧
      bag coin coin_terminates (.inr ()) = {true, false} := by
  constructor
  · rw [bag_eq_of_finished firstAnswer_terminates (x := .inr ()) (n := 1) (by decide)]
    decide
  · rw [bag_eq_of_finished coin_terminates (x := .inr ()) (n := 1) (by decide)]
    decide

/-! ## A context that steps beside the call -/

/-- **The call and the context each step once, independently**; the answer comes when both are done. -/
def interleave : Space (Bool × Bool) Unit where
  unfold p :=
    (if p.1 = false then [.inr (true, p.2)] else []) ++ (if p.2 = false then [.inr (p.1, true)] else []) ++
      (if p.1 = true ∧ p.2 = true then [.inl ()] else [])

/-- The number of steps left. -/
def stepsLeft (p : Bool × Bool) : ℕ := (if p.1 then 0 else 1) + (if p.2 then 0 else 1)

theorem interleave_terminates : Terminates interleave := by
  refine Subrelation.wf (fun {t s} child => ?_) (measure stepsLeft).wf
  show stepsLeft t < stepsLeft s
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;> simp [interleave] at child <;> rcases child with rfl | rfl <;> decide

/-- The call, keyed by nothing; it resumes the context with the call done. -/
def interleaveRegion : SpaceRegion (Bool × Bool) Unit Unit Unit :=
  ⟨fun p => if p.1 = false then some () else none, fun p _ => .inr (true, p.2)⟩

/-- The call's whole bag: one answer. -/
def oneAnswer : Unit → Option (List Unit) := fun _ => some [()]

theorem oneAnswer_terminates : Terminates (interleaveRegion.serve interleave oneAnswer) := by
  refine Subrelation.wf (fun {t s} child => ?_) (measure stepsLeft).wf
  show stepsLeft t < stepsLeft s
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;> simp [SpaceRegion.serve, interleaveRegion, oneAnswer, interleave] at child <;>
    subst child <;> decide

/-- **Purity is not enough for bags.** The context's step can come before or after the call's, so the language
completes twice from the start; served the call's whole bag, it completes once. The frame law fails: the region
is not admitted with the call's bag. -/
theorem interleaving_breaks :
    bag interleave interleave_terminates (.inr (false, false)) = Multiset.replicate 2 () ∧
      bag (interleaveRegion.serve interleave oneAnswer) oneAnswer_terminates (.inr (false, false)) =
        Multiset.replicate 1 () ∧
      ¬ interleaveRegion.Admitted interleave interleave_terminates fun _ => {()} := by
  have base : bag interleave interleave_terminates (.inr (false, false)) = Multiset.replicate 2 () := by
    rw [bag_eq_of_finished interleave_terminates (x := .inr (false, false)) (n := 3) (by decide)]
    decide
  have resumed : bag interleave interleave_terminates (.inr (true, false)) = Multiset.replicate 1 () := by
    rw [bag_eq_of_finished interleave_terminates (x := .inr (true, false)) (n := 2) (by decide)]
    decide
  refine ⟨base, ?_, ?_⟩
  · rw [bag_eq_of_finished oneAnswer_terminates (x := .inr (false, false)) (n := 3) (by decide)]
    decide
  · intro admitted
    have frame := admitted.frame (false, false) () rfl
    rw [base, Multiset.singleton_bind] at frame
    change Multiset.replicate 2 () = bag interleave interleave_terminates (.inr (true, false)) at frame
    rw [resumed] at frame
    exact absurd frame (by decide)

#print axioms bag_unique
#print axioms approx_eq_bag
#print axioms count_bag
#print axioms SpaceRegion.serve_terminates
#print axioms SpaceRegion.bag_serve_eq
#print axioms SeqFrame.bag_plug
#print axioms SeqFrame.admitted
#print axioms walks_bag
#print axioms walkRegion_admitted
#print axioms walks_served_bag
#print axioms walks_set_table_loses
#print axioms twice_bag
#print axioms twice_served_bag
#print axioms twice_set_table_loses
#print axioms coin_single_answer_loses
#print axioms interleaving_breaks

end Mettapedia.GSLT.Memo.Bags
