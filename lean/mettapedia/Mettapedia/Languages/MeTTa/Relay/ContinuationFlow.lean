module

public import Mettapedia.Languages.MeTTa.Relay.DemandRevision

/-!
# Where to resume a computation

A stack can be grafted inside a producer or interpreted on a previously
derived frontier, one frame at a time. The comparison retains failed
branches, reply binders and reads, not just the set of answers.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ContinuationFlow

open Handler AllResults RetainedAnswers RequestFrontier DemandRevision

variable {Q A B C : Type} {R : Q → Type}

/-- Adjacent frames must agree on the type delivered at their boundary.
Replies to the questions within a frame can have entirely different types. -/
inductive Stack (Q : Type) (R : Q → Type) : Type → Type → Type 1 where
  | here {X} : Stack Q R X X
  | frame {X Y Z} : (X → Program Q R Y) → Stack Q R Y Z → Stack Q R X Z

def plug {A B : Type} : Stack Q R A B → Program Q R A → Program Q R B
  | .here, p => p
  | .frame k c, p => continueWith (fun x => plug c (k x)) p

/-- Process the whole frontier through each frame before looking at
the next one. Intermediate program syntax is not an input. -/
def Follow (w : Known R) {A B : Type} : Stack Q R A B → Tree Q R A → Tree Q R B → Prop
  | .here, f, g => f = g
  | .frame k c, f, g => ∃ h, Deliver w k f h ∧ Follow w c h g

theorem distribute (c : Stack Q R B C) (k : A → Program Q R B) (p : Program Q R A) :
    plug c (continueWith k p) = continueWith (fun x => plug c (k x)) p := by
  cases c with
  | here => simp [plug]
  | frame j t =>
    simp only [plug]
    apply (representation R C).injective
    change lower (continueWith (fun b => plug t (j b)) (continueWith k p)) =
      lower (continueWith (fun x => continueWith (fun b => plug t (j b)) (k x)) p)
    simp only [lower_bind, Mettapedia.GSLT.Dynamics.ResumptionAlgebra.bind_assoc]

variable {old new : Known R} {r : Reads R} {p : Program Q R A}
  {f : Tree Q R A} {g : Tree Q R B}

theorem unique (d : Runs old r p f) {h : Tree Q R A} (e : Runs old r p h) : f = h := by
  induction d generalizing h with
  | done | failed => cases e; rfl
  | fork _ _ l r => cases e with | fork a b => rw [l a, r b]
  | stop m =>
    cases e with
    | stop => rfl
    | reply a _ => simp [m] at a
  | reply a _ ih =>
    cases e with
    | stop m => simp [m] at a
    | reply b u =>
      obtain rfl := Option.some.inj (a.symm.trans b)
      exact ih u

/-- Forward realization and no invention for arbitrarily many typed frames. -/
theorem follow_iff (d : Runs old r p f) (c : Stack Q R A B) :
    Follow old c f g ↔ Runs old r (plug c p) g := by
  induction c generalizing r with
  | here =>
    rw [Follow, plug]
    exact ⟨fun h => h ▸ d, unique d⟩
  | frame k c ih =>
    rw [Follow, plug, ← distribute]
    constructor
    · rintro ⟨_, a, b⟩
      exact (ih ((deliver_iff d k).mp a)).mp b
    · intro a
      obtain ⟨h, u⟩ := realizes old r (continueWith k p)
      exact ⟨h, (deliver_iff d k).mpr u, (ih u).mpr a⟩

/-- Only consumers reached on a successful leaf of the producer add
dependencies. A consumer that then fails can itself have used replies. -/
theorem used_iff (d : Runs old r p f) (k : A → Program Q R B) :
    Preserves old new (continueWith k p) ↔
      Preserves old new p ∧ ∀ x ∈ ready (visible f), Preserves old new (k x) := by
  induction d with
  | done | failed => simp [continueWith, Preserves, ready, visible]
  | fork _ _ l h =>
    rw [continueWith, Preserves, Preserves, l, h]
    simp only [visible, ready, Multiset.add_bind, Multiset.mem_add, or_imp, forall_and]
    tauto
  | stop m => simp [continueWith, Preserves, ready, visible, m]
  | reply a _ ih =>
    simp only [continueWith, Preserves, a, Option.some.injEq, forall_eq', ih, and_assoc]

def StableAtAnswers (old new : Known R) (c : Stack Q R A B) (f : Tree Q R A) : Prop :=
  ∀ x ∈ ready (visible f), Preserves old new (plug c (.ret x))

theorem used_stack (d : Runs old r p f) (c : Stack Q R A B) :
    Preserves old new (plug c p) ↔ Preserves old new p ∧ StableAtAnswers old new c f := by
  cases c with
  | here => simp [plug, StableAtAnswers, Preserves]
  | frame k t =>
    simpa only [StableAtAnswers, plug, continueWith] using
      used_iff (new := new) d (fun x => plug t (k x))

/-- The revision square with its precise extra premise. On the right
the producer alone is resumed and the stack is interpreted afresh.
On the left the combined frontier (including its performed work) is reused. -/
theorem square (producer : Runs old r p f) {c : Stack Q R A B}
    (used : Follow old c f g) (h : Tree Q R B) :
    Resumes new g h ↔ StableAtAnswers old new c f ∧
      ∃ next, Resumes new f next ∧ Follow new c next h := by
  rw [((follow_iff producer c).mp used).replay_iff, used_stack producer]
  constructor
  · rintro ⟨cur, ⟨hp, hc⟩, fresh⟩
    obtain ⟨next, use⟩ := realizes new r p
    exact ⟨hc, next, producer.replay_iff.mpr ⟨cur, hp, use⟩, (follow_iff use c).mpr fresh⟩
  · rintro ⟨hc, next, replay, tail⟩
    obtain ⟨cur, hp, use⟩ := producer.replay_iff.mp replay
    exact ⟨cur, ⟨hp, hc⟩, (follow_iff use c).mp tail⟩

/-- Uniformly over all future consumers, one ready value is enough to
probe *every* changed reply. At an entirely blocked or failed frontier
no frame has run yet, so the extra condition vanishes. -/
theorem all_stacks :
    (∀ (B : Type) (c : Stack Q R A B), StableAtAnswers old new c f) ↔
      ready (visible f) = 0 ∨ Refines old new := by
  constructor
  · intro h
    by_cases hz : ready (visible f) = 0
    · exact .inl hz
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hz
    right
    intro q a ha
    specialize h (R q) (.frame (fun _ => .ask q .ret) .here) x hx
    simp only [plug, continueWith, Preserves] at h
    exact (h a ha).1
  · rintro (hz | refines) B c x hx
    · simp [hz] at hx
    · exact refines.preserves _

/-- The extra premise cannot be inferred from replay of the producer.
The producer returns a number, the frame asks a Boolean question and
consumes the reply even in the case where it returns no answer. -/
theorem consumer_invalidated :
    let before : Known (fun _ : Nat => Bool) := fun _ => some false
    let after : Known (fun _ : Nat => Bool) := fun _ => some true
    let c : Stack Nat (fun _ => Bool) Nat Nat :=
      .frame (fun n => .ask n fun b => if b then .ret (n+1) else .fail) .here
    let f : Tree Nat (fun _ => Bool) Nat := .answer 7 []
    let g : Tree Nat (fun _ => Bool) Nat := .noneLeft [⟨7, false⟩]
    Follow before c f g ∧ Resumes after f f ∧
      Follow after c f (.answer 8 [⟨7, true⟩]) ∧ ¬ ∃ h, Resumes after g h := by
  intro before after c f g
  have origin : Runs before [] (.ret 7) f := .done
  have used : Follow before c f g := by
    refine ⟨_, .answer (.reply (a := false) rfl .failed), ?_⟩
    rw [Follow]
  refine ⟨used, .keep (by simp [Current]), ?_, ?_⟩
  · refine ⟨_, .answer (.reply (a := true) rfl .done), ?_⟩
    rw [Follow]
  · rintro ⟨h, u⟩
    have invalid := ((square origin used h).mp u).1 7 (by simp [ready, f, visible])
    simp [c, plug, continueWith, Preserves, before, after] at invalid

namespace Order

variable (w : Known R)

/-- Question occurrences, keeping multiplicities but hiding their continuations. -/
def waiting (rows : Multiset (Branch Q R A)) : Multiset Q :=
  rows.bind fun
    | .answer _ => 0
    | .wait q _ => {q}

theorem ready_continue (p : Program Q R A) (k : A → Program Q R B) :
    ready (run w (continueWith k p)) =
      (ready (run w p)).bind (fun a => ready (run w (k a))) := by
  unfold ready
  rw [run_continue, Multiset.bind_assoc, Multiset.bind_assoc]
  apply Multiset.bind_congr
  intro row _
  cases row <;> simp [RetainedAnswers.sequence]

theorem waiting_continue (p : Program Q R A) (k : A → Program Q R B) :
    waiting (run w (continueWith k p)) = waiting (run w p) +
      (ready (run w p)).bind (fun a => waiting (run w (k a))) := by
  unfold waiting ready
  rw [run_continue, Multiset.bind_assoc, Multiset.bind_assoc, ← Multiset.bind_add]
  apply Multiset.bind_congr
  intro row _
  cases row <;> simp [RetainedAnswers.sequence]

variable (x : Program Q R A) (y : Program Q R B) (k : A → B → Program Q R C)

/-- In a function call, the left operand produces the function and
the right operand its argument. Both can ask questions or branch. -/
def leftFirst := continueWith (fun a => continueWith (k a) y) x
def rightFirst := continueWith (fun b => continueWith (fun a => k a b) x) y

theorem ready_order :
    ready (run w (leftFirst x y k)) = ready (run w (rightFirst x y k)) := by
  simp only [leftFirst, rightFirst, ready_continue]
  exact Multiset.bind_bind _ _ (f := fun a b => ready (run w (k a b)))

private theorem copies {X Y : Type} (xs : Multiset X) (ys : Multiset Y) :
    xs.bind (fun _ => ys) = xs.card • ys := by
  induction xs using Multiset.induction_on with
  | empty => simp
  | cons a xs ih => rw [Multiset.cons_bind, ih, Multiset.card_cons, succ_nsmul, add_comm]

/-- Each result of the first operand opens a copy of the second.
The multiset of questions from bodies already reached cancels. -/
theorem waiting_order_iff :
    waiting (run w (leftFirst x y k)) = waiting (run w (rightFirst x y k)) ↔
      waiting (run w x) + (ready (run w x)).card • waiting (run w y) =
        waiting (run w y) + (ready (run w y)).card • waiting (run w x) := by
  simp only [leftFirst, rightFirst, waiting_continue, Multiset.bind_add, copies, ← add_assoc]
  rw [Multiset.bind_bind (ready (run w x)) (ready (run w y))
        (f := fun a b => waiting (run w (k a b))), add_left_inj]

theorem waiting_complete (full : ∀ q, w q ≠ none) (p : Program Q R A) :
    waiting (run w p) = 0 := by
  induction p with
  | ret | fail => simp [run, waiting]
  | choose p q ip iq =>
    unfold waiting at *
    rw [run, Multiset.add_bind, ip, iq, add_zero]
  | ask q f ih =>
    obtain ⟨a, read⟩ := Option.ne_none_iff_exists'.mp (full q)
    simpa only [run, read] using ih a

/-- In a partial world, failure and a single missing question suffice
to test whether a given operand can change sides with every other
operand at this observation. No assumption on the body is needed. -/
theorem any_operand :
    (∀ p : Program Q R B,
      waiting (run w (leftFirst x p k)) = waiting (run w (rightFirst x p k))) ↔
      (∀ q, w q ≠ none) ∨ (waiting (run w x) = 0 ∧ (ready (run w x)).card = 1) := by
  simp_rw [waiting_order_iff]
  constructor
  · intro order
    by_cases full : ∀ q, w q ≠ none
    · exact .inl full
    push Not at full
    obtain ⟨q, missing⟩ := full
    have none : waiting (run w x) = 0 := by
      simpa [run, waiting, ready] using order .fail
    right
    refine ⟨none, ?_⟩
    have test := order (.ask q (fun _ => .fail))
    rw [none] at test
    simpa [run, missing, waiting, Multiset.card_nsmul] using congrArg Multiset.card test
  · rintro (full | ⟨none, one⟩) p
    · simp [waiting_complete w full]
    · simp [none, one, one_nsmul]

theorem stable_iff :
    Preserves old new (leftFirst x y k) ↔
      Preserves old new x ∧ (ready (run old x) = 0 ∨ Preserves old new y) ∧
      ∀ a ∈ ready (run old x), ∀ b ∈ ready (run old y), Preserves old new (k a b) := by
  obtain ⟨_, dx⟩ := realizes old [] x
  obtain ⟨_, dy⟩ := realizes old [] y
  unfold leftFirst
  rw [used_iff dx, dx.visible_eq]
  simp_rw [used_iff dy, dy.visible_eq]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_, fun a ha => (h a ha).2⟩
    by_cases none : ready (run old x) = 0
    · exact .inl none
    · obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero none
      exact .inr (h a ha).1
  · rintro ⟨hx, hy, h⟩
    refine ⟨hx, fun a ha => ⟨?_, h a ha⟩⟩
    rcases hy with zero | ok
    · simp [zero] at ha
    · exact ok

theorem repeated_function {q : Q} (unknown : w q = none) (fn : R q → Program Q R C) :
    let methods := Program.choose (.ret fn) (.ret fn)
    let arg := Program.ask (R := R) q .ret
    let apply := fun g a => g a
    waiting (run w (leftFirst methods arg apply)) = {q,q} ∧
      waiting (run w (rightFirst methods arg apply)) = {q} := by
  simp [leftFirst, rightFirst, run, continueWith, waiting, unknown, Multiset.singleton_add]

end Order

end Mettapedia.Languages.MeTTa.Relay.ContinuationFlow
