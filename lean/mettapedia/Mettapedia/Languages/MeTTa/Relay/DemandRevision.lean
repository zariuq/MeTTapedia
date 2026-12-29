module

public import Mettapedia.Languages.MeTTa.Relay.DemandClients
public import Mettapedia.Languages.MeTTa.Relay.RequestFrontier

/-!
# Which clients survive a change of default?

An operand is supplied afresh at every demand, or once per branch.
The exact discriminator for equivalence on *all* operands is a family
of very small tests. Return one chosen value twice, and compare just
the numbers of successful occurrences. Two different replies, effects,
equality on answers and a finite enumeration of the result type are
all unnecessary.

This tests a client, not equivalence for one particular operand.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.DemandRevision

open Handler AllResults RetainedAnswers DemandClients

variable {Q X A : Type} {R : Q → Type}

def Unused : Client X A → Prop
  | .give _ => True
  | .either l r => Unused l ∧ Unused r
  | .demand _ => False

/-- After the first reply there is no further use on that path.
Different arms of a choice may each demand the operand. -/
def Once : Client X A → Prop
  | .give _ => True
  | .either l r => Once l ∧ Once r
  | .demand k => ∀ x, Unused (k x)

theorem unused_name (p : Program Q R X) (x : X) (c : Client X A) (h : Unused c) :
    byName p c = supplied x c := by
  induction c with
  | give => rfl
  | either l r il ir => exact congrArg₂ Program.choose (il h.1) (ir h.2)
  | demand => exact False.elim h

theorem Once.same {c : Client X A} (h : Once c) (p : Program Q R X) :
    byName p c = byNeed p c := by
  induction c with
  | give => rfl
  | either l r il ir => exact congrArg₂ Program.choose (il h.1) (ir h.2)
  | demand k =>
    rw [byName, byNeed]
    exact congrArg (fun f => continueWith f p) (funext fun x => unused_name p x (k x) (h x))

def twins (x : X) : Program Q R X := .choose (.ret x) (.ret x)

def count (known : Known R) (p : Program Q R A) : Nat := (ready (run known p)).card

theorem count_choice (known : Known R) (p q : Program Q R A) :
    count known (.choose p q) = count known p + count known q := by
  simp only [count, ready, run, Multiset.add_bind, Multiset.card_add]

theorem compare_unused (known : Known R) (x : X) (c : Client X A) :
    0 < count known (supplied x c) ∧
    count known (supplied x c) ≤ count known (byName (twins x) c) ∧
    (count known (supplied x c) = count known (byName (twins x) c) ↔ Unused c) := by
  induction c with
  | give => simp [count, ready, run, supplied, byName, Unused]
  | either l r il ir =>
    simp only [supplied, byName, count_choice, Unused, ← il.2.2, ← ir.2.2]
    omega
  | demand k ih =>
    obtain ⟨pos, le, _⟩ := ih x
    have strict := lt_of_le_of_lt le (Nat.lt_add_of_pos_right (lt_of_lt_of_le pos le))
    simp only [supplied, byName, twins, continueWith, count_choice, Unused]
    exact ⟨pos, strict.le, iff_false_intro strict.ne⟩

/-- On repeated equal replies there is no cancellation between the
individual arms: resampling can only increase the count. -/
theorem count_mono (known : Known R) (x : X) (c : Client X A) :
    count known (byNeed (twins x) c) ≤ count known (byName (twins x) c) := by
  induction c with
  | give => exact le_rfl
  | either l r il ir =>
    simp only [byNeed, byName, count_choice]
    exact Nat.add_le_add il ir
  | demand k =>
    simp only [byNeed, byName, twins, continueWith, count_choice]
    have h := (compare_unused known x (k x)).2.1
    exact Nat.add_le_add h h

inductive Uses : Client X A → Prop where
  | demand (k : X → Client X A) : Uses (.demand k)
  | left {l r} : Uses l → Uses (.either l r)
  | right {l r} : Uses r → Uses (.either l r)

theorem uses_iff (c : Client X A) : Uses c ↔ ¬ Unused c := by
  induction c with
  | give => exact ⟨(fun h => nomatch h), fun h => (h trivial).elim⟩
  | either l r il ir =>
    rw [Unused, not_and_or, ← il, ← ir]
    constructor
    · intro u; cases u with
      | left h => exact Or.inl h
      | right h => exact Or.inr h
    · exact fun h => h.elim Uses.left Uses.right
  | demand k => exact ⟨fun _ h => h, fun _ => .demand k⟩

/-- A finite path to a second demand, given the first reply. -/
inductive Repeats (x : X) : Client X A → Prop where
  | demand {k : X → Client X A} : Uses (k x) → Repeats x (.demand k)
  | left {l r} : Repeats x l → Repeats x (.either l r)
  | right {l r} : Repeats x r → Repeats x (.either l r)

theorem repeats_iff (known : Known R) (x : X) (c : Client X A) :
    Repeats x c ↔ count known (byNeed (twins x) c) < count known (byName (twins x) c) := by
  induction c with
  | give => exact ⟨(fun h => nomatch h), fun lt => (Nat.lt_irrefl _ lt).elim⟩
  | either l r il ir =>
    have left := count_mono known x l
    have right := count_mono known x r
    simp only [byNeed, byName, count_choice]
    constructor
    · intro h
      cases h with
      | left h => exact Nat.add_lt_add_of_lt_of_le (il.mp h) right
      | right h => exact Nat.add_lt_add_of_le_of_lt left (ir.mp h)
    · intro h
      suffices Repeats x l ∨ Repeats x r from this.elim Repeats.left Repeats.right
      rw [il, ir]
      omega
  | demand k =>
    have step : Repeats x (.demand k) ↔ Uses (k x) := by
      constructor
      · intro h; cases h with | demand u => exact u
      · exact Repeats.demand
    obtain ⟨_, le, iff⟩ := compare_unused known x (k x)
    rw [step, uses_iff, ← iff]
    simp only [byNeed, byName, twins, continueWith, count_choice] at le ⊢
    omega

theorem once_iff_twins (known : Known R) (c : Client X A) :
    Once c ↔ ∀ x, count known (byNeed (twins x) c) = count known (byName (twins x) c) := by
  refine ⟨fun h x => congrArg (count known) (h.same _).symm, ?_⟩
  suffices (∀ x, ¬ Repeats x c) → Once c by
    exact fun h => this fun x r => (repeats_iff known x c).mp r |>.ne (h x)
  intro no
  induction c with
  | give => trivial
  | either l r il ir =>
    exact ⟨il (fun x h => no x (.left h)), ir (fun x h => no x (.right h))⟩
  | demand k =>
    intro x
    by_contra h
    exact no x (.demand ((uses_iff _).mpr h))

/-- A test of cardinals suffices for equality of entire request programs,
hence for observers of questions, failure, multiplicity and continuations. -/
theorem tests_complete (known : Known R) (c : Client X A) :
    (∀ x, count known (byNeed (twins x) c) = count known (byName (twins x) c)) ↔
      ∀ p : Program Q R X, byName p c = byNeed p c := by
  exact ⟨fun h => ((once_iff_twins known c).mpr h).same,
         fun h x => congrArg (count known) (h (twins x)).symm⟩

/-- Eagerness has a different boundary for the request-tree observer:
it forces before the first choice, even if both arms use the value. -/
theorem eager_iff (c : Client X A) :
    (∀ p : Program Q R X, eager p c = byNeed p c) ↔
      ∃ k : X → Client X A, c = .demand k := by
  constructor
  · intro h
    specialize h .fail
    cases c with
    | give | either => cases h
    | demand k => exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩ p
    rfl

/-- A client may mention its operand twice yet never demand it twice in
one branch. The two arms are independently guarded. -/
theorem one_per_arm (p : Program Q R X) :
    let once : Client X X := .demand .give
    byName p (.either once once) = byNeed p (.either once once) := by
  intro once
  have arm : Once once := fun _ => trivial
  exact Once.same (c := .either once once) ⟨arm, arm⟩ p

/-- On the other hand, even a client that discards both replies can
notice resampling. A set of output values would conceal this. -/
theorem same_value_different_price (known : Known R) (x : X) (a : A) :
    let c : Client X A := .demand fun _ => .demand fun _ => .give a
    ready (run known (byNeed (twins x) c)) = {a, a} ∧
    ready (run known (byName (twins x) c)) = {a, a, a, a} := by
  simp [ready, run, byNeed, byName, supplied, continueWith, twins]

open RequestFrontier

variable {B : Type}

/-- Consume a frontier without inspecting the syntax of its producer.
At a wait, graft the consumer below the reply binder. In particular
a reply is not necessarily the result of the operand. -/
inductive Deliver (w : Known R) (k : A → Program Q R B) :
    Tree Q R A → Tree Q R B → Prop where
  | answer {x r g} : Runs w r (k x) g → Deliver w k (.answer x r) g
  | failed {r} : Deliver w k (.noneLeft r) (.noneLeft r)
  | fork {l r a b} : Deliver w k l a → Deliver w k r b → Deliver w k (.both l r) (.both a b)
  | wait {q : Q} {h : R q → Program Q R A} {r} :
      Deliver w k (.wait q h r) (.wait q (fun a => continueWith k (h a)) r)

/-- Either run the composed program or deliver the already derived
frontier. Both directions preserve the read history at every leaf. -/
theorem deliver_iff {w : Known R} {r : Reads R} {p : Program Q R A}
    {f : Tree Q R A} {g : Tree Q R B} (producer : Runs w r p f) (k : A → Program Q R B) :
    Deliver w k f g ↔ Runs w r (continueWith k p) g := by
  induction producer generalizing g with
  | done =>
    constructor
    · intro d; cases d with | answer h => exact h
    · exact fun h => .answer h
  | failed =>
    rw [continueWith]
    constructor
    · intro d; cases d; exact .failed
    · intro d; cases d; exact .failed
  | fork _ _ l r =>
    rw [continueWith]
    constructor
    · intro d
      cases d with | fork a b => exact .fork (l.mp a) (r.mp b)
    · intro d
      cases d with | fork a b => exact .fork (l.mpr a) (r.mpr b)
  | stop missing =>
    rw [continueWith]
    constructor
    · intro d; cases d; exact .stop missing
    · intro d
      cases d with
      | stop => exact .wait
      | reply read _ => simp [missing] at read
  | reply read _ ih =>
    rw [continueWith]
    constructor
    · exact fun d => .reply read (ih.mp d)
    · intro d
      cases d with
      | stop missing => simp [missing] at read
      | reply read' rest =>
        obtain rfl := Option.some.inj (read.symm.trans read')
        exact ih.mpr rest

end Mettapedia.Languages.MeTTa.Relay.DemandRevision
