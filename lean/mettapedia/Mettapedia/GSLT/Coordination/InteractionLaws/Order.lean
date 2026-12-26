module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Uses

/-!
# What is passed over keeps its place

A receiver that wants some of the messages passes over the others. Three things can be asked of it, and each has its own
condition. `line` says in which order a state holds its messages.

* **It isn't held up** (`Answers.passes_over`): it goes on as soon as what it wants is there, whatever stands before it.
  This is `Answers`. A channel of which only the first message is looked at doesn't (`Controls.head_only_waits`).
* **What it passes over keeps its place** (`passed_over_in_place`): afterwards the messages that nobody took stand in
  the line as before, and behind them those that came. This is `KeepsPlaces`, with `Leaves`: a step may take things out
  of the line and put new ones behind it, and moves nothing (`KeepsPlaces.run`). A receiver that takes what it doesn't
  want and sends it again loses the places (`Controls.sending_again_loses_places`).
* **First come, first served** (`InOrder.run`): what is taken of a kind are the oldest of it. This isn't common to all
  systems. Where it holds, two receivers that could both take a message would take the same one, the oldest
  (`InOrder.both_take_the_oldest`); so where the choice is open, no order of the messages makes it hold
  (`Open.no_order`).

`onLine` is the system of some rules on a line of things. It leaves open which firings are preferred, keeps the places
whatever is preferred (`onLine_places`), and serves in order if the oldest is preferred (`onLine_inOrder`).

A bag has no places (`no_places_in_a_bag`). So of the three only the first can be asked of a system whose messages are
in a bag. That no receive on bags does what the receive of a mailbox does is
`Languages.Erlang.Mailbox.no_perm_invariant_receive`.

Receives that pass over messages and leave them in the mailbox are those of Erlang (Erlang/OTP reference manual,
*Expressions*, section Receive).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids)

universe u v

namespace Interaction

variable {State : Type u} {Thing : Type v} {S : Interaction State Thing}

/-- **A receiver isn't held up by what it doesn't want**: where all that a rule uses is there, and it excludes nothing,
a step is possible, whatever else is there. -/
theorem Answers.passes_over [DecidableEq Thing] {rules : Rule Thing → Prop} (answers : S.Answers rules) {ρ : Rule Thing}
    (rule : rules ρ) (positive : ρ.Positive) {s : State} (there : ρ.redex ≤ S.holds s) :
    ∃ σ t, rules σ ∧ S.Step s σ t :=
  answers rule ⟨there, fun x _ => positive x⟩

/-! ## Places in a line -/

section Places

variable (S) in
/-- **Nothing is moved**: after a step the line is what is left of the old one, in the old order, and behind it
something that the step made. -/
def KeepsPlaces (line : State → List Thing) : Prop := ∀ ⦃s : State⦄ ⦃ρ : Rule Thing⦄ ⦃t : State⦄, S.Step s ρ t →
  ∃ kept new : List Thing, kept.Sublist (line s) ∧ (new : Multiset Thing) ≤ ρ.make ∧ line t = kept ++ new

variable {line : State → List Thing}

/-- The same over a run. -/
theorem KeepsPlaces.run (places : S.KeepsPlaces line) {s t : State} {steps : List (Rule Thing)}
    (run : S.Run s steps t) : ∃ kept new : List Thing, kept.Sublist (line s) ∧
      (new : Multiset Thing) ≤ (steps.map Rule.make).sum ∧ line t = kept ++ new := by
  induction run with
  | nil s => exact ⟨line s, [], List.Sublist.refl _, by simp, (List.append_nil _).symm⟩
  | cons step _ ih =>
      obtain ⟨kept, new, still, made, whole⟩ := places step
      obtain ⟨kept', new', still', made', whole'⟩ := ih
      rw [whole, List.sublist_append_iff] at still'
      obtain ⟨old, came, rfl, isOld, isNew⟩ := still'
      refine ⟨old, came ++ new', isOld.trans still, ?_, by rw [whole', List.append_assoc]⟩
      rw [List.map_cons, List.sum_cons, ← Multiset.coe_add]
      exact add_le_add ((Multiset.coe_le.mpr isNew.subperm).trans made) made'

variable {q : Thing → Prop} [DecidablePred q]

theorem countP_makes (steps : List (Rule Thing)) : (steps.map Rule.make).sum.countP q = made q steps := by
  induction steps with
  | nil => simp
  | cons ρ steps ih => simp [ih]

/-- **What is passed over keeps its place.** All things of the kind `q` are in the line, and no step of the run takes
one. Then afterwards they stand in the line as before, and behind them those that the steps made. -/
theorem passed_over_in_place (places : S.KeepsPlaces line)
    (inLine : ∀ s, (S.holds s).countP q = (line s).countP q) (leaves : S.Leaves q) {s t : State}
    {steps : List (Rule Thing)} (run : S.Run s steps t) (passed : ∀ ρ ∈ steps, ¬ Takes q ρ) :
    ∃ came : List Thing, (line t).filter q = (line s).filter q ++ came ∧ came.length = made q steps := by
  obtain ⟨kept, new, still, made', whole⟩ := places.run run
  have more := leaves.run run
  rw [taken_eq_zero_iff.mpr passed, inLine, inLine, whole, List.countP_append, List.countP_eq_length_filter,
    List.countP_eq_length_filter, List.countP_eq_length_filter] at more
  have few : (new.filter q).length ≤ made q steps := by
    rw [← List.countP_eq_length_filter, ← countP_makes, ← Multiset.coe_countP]
    exact Multiset.countP_le_of_le q made'
  have same : kept.filter q = (line s).filter q := (still.filter q).eq_of_length_le (by omega)
  refine ⟨new.filter q, by rw [whole, List.filter_append, same], ?_⟩
  rw [same] at more
  omega

end Places

/-! ## First come, first served -/

section Order

variable {line : State → List Thing} {q : Thing → Prop} [DecidablePred q]

variable (S) in
/-- **First come, first served**, for things of the kind `q`: what a step takes of them stood before all others, and
what it makes of them stands behind all others. -/
def InOrder (line : State → List Thing) (q : Thing → Prop) [DecidablePred q] : Prop :=
  ∀ ⦃s : State⦄ ⦃ρ : Rule Thing⦄ ⦃t : State⦄, S.Step s ρ t → ∃ out new : List Thing,
    (out : Multiset Thing) = ρ.take.filter q ∧ (new : Multiset Thing) = ρ.make.filter q ∧
      (line s).filter q ++ new = out ++ (line t).filter q

/-- **Over a run**: the things of the kind that were there and came, in this order, are those that the steps took, one
step after the other, and then those that are left. -/
theorem InOrder.run (order : S.InOrder line q) {s t : State} {steps : List (Rule Thing)} (run : S.Run s steps t) :
    ∃ served came : List (List Thing),
      List.Forall₂ (fun ρ out => (out : Multiset Thing) = ρ.take.filter q) steps served ∧
        List.Forall₂ (fun ρ new => (new : Multiset Thing) = ρ.make.filter q) steps came ∧
          (line s).filter q ++ came.flatten = served.flatten ++ (line t).filter q := by
  induction run with
  | nil s => exact ⟨[], [], .nil, .nil, by simp⟩
  | cons step _ ih =>
      obtain ⟨out, new, takes, makes, one⟩ := order step
      obtain ⟨served, came, all, all', rest⟩ := ih
      refine ⟨out :: served, new :: came, .cons takes all, .cons makes all', ?_⟩
      rw [List.flatten_cons, List.flatten_cons, ← List.append_assoc, one, List.append_assoc, rest, List.append_assoc]

/-- **Whoever takes one takes the oldest.** -/
theorem InOrder.oldest (order : S.InOrder line q) {s t : State} {ρ : Rule Thing} (step : S.Step s ρ t)
    (takes : Takes q ρ) {x : Thing} {rest : List Thing} (first : (line s).filter q = x :: rest) : x ∈ ρ.take := by
  obtain ⟨out, new, taken', _, whole⟩ := order step
  obtain ⟨y, member, kind⟩ := takes
  have inside : y ∈ out := Multiset.mem_coe.mp (taken' ▸ Multiset.mem_filter.mpr ⟨member, kind⟩)
  cases out with
  | nil => cases inside
  | cons z out =>
      rw [first, List.cons_append, List.cons_append] at whole
      have same : x = z := (List.cons.inj whole).1
      have : z ∈ ρ.take.filter q := taken' ▸ Multiset.mem_coe.mpr List.mem_cons_self
      exact same ▸ (Multiset.mem_filter.mp this).1

/-- **Two steps that are both possible take the same one**, the oldest. All things of the kind are in the line. -/
theorem InOrder.both_take_the_oldest [DecidableEq Thing] (order : S.InOrder line q)
    (inLine : ∀ s, (S.holds s).countP q = (line s).countP q) (finds : S.Finds) {s t t' : State} {ρ σ : Rule Thing}
    (step : S.Step s ρ t) (step' : S.Step s σ t') (takes : Takes q ρ) (takes' : Takes q σ) :
    ∃ x, q x ∧ x ∈ ρ.take ∧ x ∈ σ.take := by
  have there : 0 < (S.holds s).countP q := by
    obtain ⟨x, member, kind⟩ := takes
    exact Multiset.countP_pos.mpr ⟨x, Multiset.mem_of_le (finds step).1 member, kind⟩
  rw [inLine, List.countP_eq_length_filter] at there
  obtain ⟨x, rest, first⟩ := List.exists_cons_of_length_pos there
  have member : x ∈ (line s).filter q := first ▸ List.mem_cons_self
  exact ⟨x, by simpa using (List.mem_filter.mp member).2, order.oldest step takes first,
    order.oldest step' takes' first⟩

/-- **Where the choice is open there is no order.** Two rules are enabled in one state, and the things of the kind that
one of them takes are others than those that the other takes. If each of them can go, then no line of the things is
served in order. -/
theorem Open.no_order [DecidableEq Thing] {rules : Rule Thing → Prop} (possible : S.Open rules)
    (inLine : ∀ s, (S.holds s).countP q = (line s).countP q) (finds : S.Finds) {s : State} {ρ σ : Rule Thing}
    (rule : rules ρ) (rule' : rules σ) (ready : ρ.Enabled (S.holds s)) (ready' : σ.Enabled (S.holds s))
    (takes : Takes q ρ) (takes' : Takes q σ) (apart : ∀ x ∈ ρ.take, q x → x ∉ σ.take) :
    ¬ S.InOrder line q := fun order =>
  let ⟨_, step⟩ := possible rule ready
  let ⟨_, step'⟩ := possible rule' ready'
  let ⟨x, kind, here, here'⟩ := order.both_take_the_oldest inLine finds step step' takes takes'
  apart x here kind here'

/-- **A bag has no places.** Two different things can come, in either order, and the bag is then the same. So no line of
its things keeps the places. -/
theorem no_places_in_a_bag [DecidableEq Thing] {S : Interaction (Multiset Thing) Thing} {x y : Thing} (differ : x ≠ y)
    (comes : ∀ z M, z = x ∨ z = y → S.Step M ⟨0, 0, {z}, fun _ => false⟩ (z ::ₘ M)) {line : Multiset Thing → List Thing}
    (whole : ∀ M, (line M : Multiset Thing) = M) : ¬ S.KeepsPlaces line := by
  intro places
  have then_ : ∀ z w, z = x ∨ z = y → w = x ∨ w = y → z ≠ w → line {w, z} = [z, w] := by
    intro z w hz hw other
    obtain ⟨kept, new, still, made', same⟩ := places (comes w {z} hw)
    have first : line {z} = [z] := Multiset.coe_eq_singleton.mp (whole _)
    rw [first] at still
    have all : (kept : Multiset Thing) + new = {w, z} := by rw [Multiset.coe_add, ← same, whole]; rfl
    have few : new.length ≤ 1 := Multiset.card_le_card made'
    have two : kept.length + new.length = 2 := by simpa using congrArg Multiset.card all
    have old : kept = [z] := still.eq_of_length_le (by simp; omega)
    subst old
    have : (new : Multiset Thing) = {w} := by
      rw [Multiset.pair_comm, Multiset.coe_singleton, Multiset.singleton_add] at all
      exact (Multiset.cons_inj_right z).mp all
    rw [show (w ::ₘ {z} : Multiset Thing) = {w, z} from rfl] at same
    rw [same, Multiset.coe_eq_singleton.mp this]
    rfl
  have one := then_ x y (.inl rfl) (.inr rfl) differ
  have other := then_ y x (.inr rfl) (.inl rfl) differ.symm
  rw [Multiset.pair_comm, other] at one
  exact differ (List.cons.inj one).1.symm

end Order

/-! ## Rules on a line of things -/

section OnLine

variable [DecidableEq Thing]

/-- **Some rules on a line of things.** What a firing takes leaves the line, of equal things the first ones, and what it
makes comes behind. `prefers` says which firings are made: a scheduler chooses among those that are possible. -/
def onLine (rules : Rule Thing → Prop) (prefers : List Thing → Rule Thing → Prop) : Interaction (List Thing) Thing where
  holds l := l
  Step l ρ l' := rules ρ ∧ ρ.Enabled (l : Multiset Thing) ∧ prefers l ρ ∧ ∃ out new : List Thing,
    (out : Multiset Thing) = ρ.take ∧ (new : Multiset Thing) = ρ.make ∧ l' = l.diff out ++ new

variable (rules : Rule Thing → Prop) (prefers : List Thing → Rule Thing → Prop)

/-- It is within the system of the rules on bags. -/
theorem onLine_within : Within (onLine rules prefers) (ofRules rules) (fun l => (l : Multiset Thing)) := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro l ρ _ ⟨rule, ready, _, out, new, takes, makes, rfl⟩
  refine ⟨rule, ready, ?_⟩
  rw [Rule.result, ← takes, ← makes, ← Multiset.coe_add, Multiset.coe_sub]

theorem onLine_exact : (onLine rules prefers).Exact := (onLine_within rules prefers).exact (ofRules_exact rules)

/-- **It keeps the places**, whatever is preferred. -/
theorem onLine_places : (onLine rules prefers).KeepsPlaces id := by
  rintro l ρ _ ⟨_, _, _, out, new, _, makes, rfl⟩
  exact ⟨l.diff out, new, List.diff_sublist _ _, makes.le, rfl⟩

variable {rules prefers}

/-- **It answers** if some firing is preferred wherever one is possible. -/
theorem onLine_answers (some_ : ∀ (l : List Thing) (ρ : Rule Thing), rules ρ → ρ.Enabled (l : Multiset Thing) →
    ∃ σ, rules σ ∧ σ.Enabled (l : Multiset Thing) ∧ prefers l σ) : (onLine rules prefers).Answers rules := by
  intro l ρ rule ready
  obtain ⟨σ, rule', ready', preferred⟩ := some_ l ρ rule ready
  exact ⟨σ, _, rule', rule', ready', preferred, σ.take.toList, σ.make.toList, Multiset.coe_toList _,
    Multiset.coe_toList _, rfl⟩

theorem filter_diff (q : Thing → Prop) [DecidablePred q] (l out : List Thing) :
    (l.diff out).filter q = (l.filter q).diff (out.filter q) := by
  induction out generalizing l with
  | nil => simp
  | cons a out ih =>
      rw [List.diff_cons, ih, ← List.erase_filter]
      by_cases kind : q a
      · rw [List.filter_cons_of_pos (by simpa using kind), List.diff_cons]
      · rw [List.filter_cons_of_neg (by simpa using kind), List.erase_of_not_mem (by simp [kind])]

theorem diff_front (out rest : List Thing) : (out ++ rest).diff out = rest := by
  induction out with
  | nil => simp
  | cons a out ih => rw [List.cons_append, List.diff_cons, List.erase_cons_head, ih]

/-- **It serves in order** if what is preferred takes the first ones of the kind. -/
theorem onLine_inOrder {q : Thing → Prop} [DecidablePred q] (oldest : ∀ (l : List Thing) (ρ : Rule Thing), rules ρ →
      ρ.Enabled (l : Multiset Thing) → prefers l ρ →
        ∃ out rest : List Thing, l.filter q = out ++ rest ∧ (out : Multiset Thing) = ρ.take.filter q) :
    (onLine rules prefers).InOrder id q := by
  rintro l ρ _ ⟨rule, ready, preferred, out, new, takes, makes, rfl⟩
  obtain ⟨first, rest, split, taken'⟩ := oldest l ρ rule ready preferred
  refine ⟨first, new.filter q, taken', by rw [← Multiset.filter_coe, makes], ?_⟩
  have same : (out.filter q).Perm first := Multiset.coe_eq_coe.mp (by rw [← Multiset.filter_coe, takes, taken'])
  change l.filter q ++ _ = first ++ (l.diff out ++ new).filter q
  rw [List.filter_append, filter_diff, same.diff_left, split, diff_front, List.append_assoc]

end OnLine

end Interaction

/-! ## What happens without the conditions -/

namespace Controls

open Interaction

/-- Messages of two kinds, somebody who wants one of the kind `a`, and what he got. -/
inductive Mail where
  | x (n : ℕ)
  | a (n : ℕ)
  | wants
  | got (n : ℕ)
  deriving DecidableEq

open Mail

def isA : Mail → Bool
  | a _ => true
  | _ => false

def isX : Mail → Bool
  | x _ => true
  | _ => false

def getsA (n : ℕ) : Rule Mail := ⟨{wants, a n}, 0, {got n}, fun _ => false⟩

def someA (ρ : Rule Mail) : Prop := ∃ n, ρ = getsA n

/-- The oldest message of the kind is preferred. -/
def oldestA (l : List Mail) (ρ : Rule Mail) : Prop := ∃ n rest, l.filter isA = a n :: rest ∧ ρ = getsA n

/-- Receives that pass over messages and take the oldest that they want. -/
abbrev selective : Interaction (List Mail) Mail := onLine someA oldestA

theorem enabled_getsA {l : List Mail} {n : ℕ} (there : wants ∈ l) (message : a n ∈ l) :
    (getsA n).Enabled (l : Multiset Mail) :=
  ⟨(Multiset.cons_le_of_notMem (by simp)).mpr ⟨there, Multiset.singleton_le.mpr message⟩, fun _ _ => rfl⟩

theorem selective_answers : selective.Answers someA := by
  refine onLine_answers fun l ρ rule ready => ?_
  obtain ⟨n, rfl⟩ := rule
  have there : wants ∈ (l : Multiset Mail) := Multiset.mem_of_le ready.1 (by simp [getsA, Rule.redex])
  have message : a n ∈ (l : Multiset Mail) := Multiset.mem_of_le ready.1 (by simp [getsA, Rule.redex])
  obtain ⟨y, rest, first⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_mem (List.mem_filter.mpr ⟨Multiset.mem_coe.mp message, rfl⟩ : a n ∈ l.filter isA))
  have inside : y ∈ l.filter isA := first ▸ List.mem_cons_self
  obtain ⟨member, kind⟩ := List.mem_filter.mp inside
  cases y with
  | a m => exact ⟨getsA m, ⟨m, rfl⟩, enabled_getsA (Multiset.mem_coe.mp there) member, m, rest, first, rfl⟩
  | _ => cases kind

theorem selective_inOrder : selective.InOrder id (fun y => isA y = true) := by
  refine onLine_inOrder fun l ρ _ _ ⟨n, rest, first, same⟩ => ⟨[a n], rest, ?_, ?_⟩
  · rw [List.singleton_append, ← first]
    exact List.filter_congr fun y _ => by simp
  · rw [same]
    rfl

/-- **With the conditions**: of the four messages it gets the oldest that it wants. The others keep their places. -/
theorem passes_over_the_first : selective.Step [x 1, a 2, x 3, a 4, wants] (getsA 2) [x 1, x 3, a 4, got 2] ∧
    ∀ ρ l, selective.Step [x 1, a 2, x 3, a 4, wants] ρ l → ρ = getsA 2 := by
  refine ⟨⟨⟨2, rfl⟩, by decide, ⟨2, [a 4], rfl, rfl⟩, [wants, a 2], [got 2], rfl, rfl, rfl⟩, ?_⟩
  rintro ρ l ⟨_, _, ⟨n, rest, first, rfl⟩, _⟩
  have : a 2 = a n := (List.cons.inj first).1
  cases this
  rfl

/-- **Without `Answers`**: a channel of which only the first message is looked at. The message that is wanted stands
behind another, and nothing is possible. The places are kept, and every step is the firing of its rule. -/
theorem head_only_waits : ∃ prefers, (onLine someA prefers).Exact ∧ (onLine someA prefers).KeepsPlaces id ∧
    (getsA 2).Enabled ((onLine someA prefers).holds [x 1, a 2, wants]) ∧
      ∀ ρ l, ¬ (onLine someA prefers).Step [x 1, a 2, wants] ρ l := by
  refine ⟨fun l ρ => ∃ n, l.head? = some (a n) ∧ ρ = getsA n, onLine_exact _ _, onLine_places _ _,
    enabled_getsA (by decide) (by decide), ?_⟩
  rintro ρ l ⟨_, _, ⟨n, first, _⟩, _⟩
  cases first

/-- A receiver takes a message that it doesn't want, and sends it again. -/
def sendsAgain (n : ℕ) : Rule Mail := ⟨{x n}, 0, {x n}, fun _ => false⟩

/-- **Whoever takes what it doesn't want and sends it again** loses its place: afterwards it stands behind the other. -/
theorem sending_again_loses_places : (onLine (fun _ : Rule Mail => True) fun _ _ => True).Step [x 1, x 3, wants]
    (sendsAgain 1) [x 3, wants, x 1] ∧ ¬ [x 1, x 3].IsPrefix ([x 3, wants, x 1].filter isX) :=
  ⟨⟨trivial, by decide, trivial, [x 1], [x 1], rfl, rfl, rfl⟩, by decide⟩

/-- **Without `KeepsPlaces`**: a mailbox that forgets the order. Nobody took the two messages, and they stand the other
way round. -/
theorem in_place_needs_places : ∃ S : Interaction (List Mail) Mail, S.Exact ∧ (∀ l, S.holds l = l) ∧
    ∃ s ρ t, S.Step s ρ t ∧ (∀ y ∈ ρ.take, isX y = false) ∧ ¬ (s.filter isX).IsPrefix (t.filter isX) :=
  ⟨⟨fun l => l, fun l ρ l' => ρ.Enabled (l : Multiset Mail) ∧ (l' : Multiset Mail) = ρ.result l⟩,
    fun _ _ _ step => step, fun _ => rfl, [x 1, x 3, a 2, wants], getsA 2, [x 3, x 1, got 2],
    ⟨by decide, by decide⟩, by decide, by decide⟩

/-- **Without `Leaves`**: a mailbox that is emptied of what is passed over. -/
theorem in_place_needs_leaves : ∃ S : Interaction (List Mail) Mail, S.KeepsPlaces id ∧ S.FindsEach ∧
    (∀ l, S.holds l = l) ∧ ∃ s ρ t, S.Step s ρ t ∧ (∀ y ∈ ρ.take, isX y = false) ∧
      ¬ (s.filter isX).IsPrefix (t.filter isX) := by
  refine ⟨⟨fun l => l, fun l ρ l' => ρ.redex ≤ (l : Multiset Mail) ∧ l' = []⟩, ?_, fun _ _ _ step => step.1,
    fun _ => rfl, [x 1, a 2, wants], getsA 2, [], ⟨by decide, rfl⟩, by decide, by decide⟩
  rintro l ρ _ ⟨_, rfl⟩
  exact ⟨[], [], List.nil_sublist _, by simp, rfl⟩

/-- **If messages are there that aren't in the line**, one comes and the line doesn't show it. -/
theorem in_place_needs_inLine : ∃ S : Interaction (Multiset Mail) Mail, S.Exact ∧ S.KeepsPlaces (fun _ => []) ∧
    ∃ s ρ t, S.Step s ρ t ∧ (∀ y ∈ ρ.take, isX y = false) ∧ made (fun y => isX y = true) [ρ] = 1 :=
  ⟨ofRules fun _ => True, ofRules_exact _, fun _ _ _ _ => ⟨[], [], List.Sublist.refl _, by simp, rfl⟩, 0,
    ⟨0, 0, {x 1}, fun _ => false⟩, {x 1}, ⟨trivial, by decide, by decide⟩, by decide, by decide⟩

/-- **Where either message can be the one**, the messages aren't served in order, though the places are kept. -/
theorem either_is_not_in_order : let S := onLine someA fun _ _ => True
    S.Exact ∧ S.KeepsPlaces id ∧ ¬ S.InOrder id (fun y => isA y = true) := by
  refine ⟨onLine_exact _ _, onLine_places _ _, ?_⟩
  have possible : (onLine someA fun _ _ => True).Open someA := fun l ρ rule ready =>
    ⟨_, rule, ready, trivial, ρ.take.toList, ρ.make.toList, Multiset.coe_toList _, Multiset.coe_toList _, rfl⟩
  exact possible.no_order (line := id) (fun _ => Multiset.coe_countP _ _) (onLine_exact _ _).finds
    (s := [a 2, a 4, wants])
    ⟨2, rfl⟩ ⟨4, rfl⟩ (enabled_getsA (by decide) (by decide)) (enabled_getsA (by decide) (by decide))
    ⟨a 2, by simp [getsA], rfl⟩ ⟨a 4, by simp [getsA], rfl⟩ (by simp [getsA, isA])

/-- **In a bag** where anything can come nothing has a place, whatever line one makes of it. -/
theorem a_bag_keeps_no_places (line : Multiset Mail → List Mail) (whole : ∀ M, (line M : Multiset Mail) = M) :
    ¬ (ofRules fun _ : Rule Mail => True).KeepsPlaces line :=
  no_places_in_a_bag (S := ofRules fun _ => True) (x := x 1) (y := x 3) (by decide)
    (fun z M _ => ⟨trivial, ⟨Multiset.zero_le _, fun _ _ => rfl⟩, by
      change z ::ₘ M = M - 0 + {z}
      rw [tsub_zero, add_comm, Multiset.singleton_add]⟩) whole

end Controls

#print axioms Interaction.Answers.passes_over
#print axioms Interaction.KeepsPlaces.run
#print axioms Interaction.passed_over_in_place
#print axioms Interaction.InOrder.run
#print axioms Interaction.InOrder.both_take_the_oldest
#print axioms Interaction.Open.no_order
#print axioms Interaction.no_places_in_a_bag
#print axioms Interaction.onLine_within
#print axioms Interaction.onLine_places
#print axioms Interaction.onLine_answers
#print axioms Interaction.onLine_inOrder
#print axioms Controls.selective_answers
#print axioms Controls.selective_inOrder
#print axioms Controls.passes_over_the_first
#print axioms Controls.either_is_not_in_order

end Mettapedia.GSLT.Coordination.InteractionLaws
