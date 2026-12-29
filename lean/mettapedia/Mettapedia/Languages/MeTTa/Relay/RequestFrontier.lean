module

public import Mettapedia.Languages.MeTTa.Relay.RetainedAnswers

/-!
# Reads that justify a retained frontier

A failed branch leaves no answer but may depend on an earlier reply.
A recheck of all its reads protects the shape of the search, not just
the returned values. The run and resumption judgments below use
dependent requests, of which homogeneous table lookup is an instance.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestFrontier

open Handler AllResults RetainedAnswers

variable {Q A : Type} {R : Q → Type}

abbrev Reads (R : Q → Type) := List (Σ q, R q)

def Current (w : Known R) (reads : Reads R) : Prop :=
  ∀ item ∈ reads, w item.1 = some item.2

@[simp] theorem current_cons {w : Known R} {q : Q} {a : R q} {r : Reads R} :
    Current w (⟨q,a⟩ :: r) ↔ w q = some a ∧ Current w r := by
  simp [Current]

inductive Tree (Q : Type) (R : Q → Type) (A : Type) where
  | answer : A → Reads R → Tree Q R A
  | noneLeft : Reads R → Tree Q R A
  | wait : (q : Q) → (R q → Program Q R A) → Reads R → Tree Q R A
  | both : Tree Q R A → Tree Q R A → Tree Q R A

inductive Runs (w : Known R) : Reads R → Program Q R A → Tree Q R A → Prop where
  | done {r a} : Runs w r (.ret a) (.answer a r)
  | failed {r} : Runs w r .fail (.noneLeft r)
  | fork {r p l q h} : Runs w r p l → Runs w r q h → Runs w r (.choose p q) (.both l h)
  | stop {r q k} : w q = none → Runs w r (.ask q k) (.wait q k r)
  | reply {r q a f} {k : R q → Program Q R A} :
      w q = some a → Runs w (⟨q,a⟩ :: r) (k a) f → Runs w r (.ask q k) f

inductive Resumes (w : Known R) : Tree Q R A → Tree Q R A → Prop where
  | wake {r q k f} : Current w r → Runs w r (.ask q k) f → Resumes w (.wait q k r) f
  | keep {r a} : Current w r → Resumes w (.answer a r) (.answer a r)
  | still {r} : Current w r → Resumes w (.noneLeft r) (.noneLeft r)
  | pair {a b c d} : Resumes w a c → Resumes w b d → Resumes w (.both a b) (.both c d)

def visible : Tree Q R A → Multiset (Branch Q R A)
  | .answer a _ => {.answer a}
  | .noneLeft _ => 0
  | .wait q k _ => {.wait q k}
  | .both l r => visible l + visible r

variable {w v : Known R} {r : Reads R} {p : Program Q R A} {f g : Tree Q R A}

theorem realizes (w : Known R) (r : Reads R) (p : Program Q R A) :
    ∃ f, Runs w r p f := by
  induction p generalizing r with
  | ret a => exact ⟨_, .done⟩
  | fail => exact ⟨_, .failed⟩
  | choose p q ip iq =>
    obtain ⟨_, l⟩ := ip r
    obtain ⟨_, h⟩ := iq r
    exact ⟨_, .fork l h⟩
  | ask q k ih =>
    cases e : w q with
    | none => exact ⟨_, .stop e⟩
    | some a =>
      obtain ⟨_, h⟩ := ih a (⟨q,a⟩ :: r)
      exact ⟨_, .reply e h⟩

theorem Runs.visible_eq (h : Runs w r p f) : visible f = run w p := by
  induction h with
  | done | failed => rfl
  | fork _ _ l h => simp [visible, run, l, h]
  | stop e => simp [visible, run, e]
  | reply e _ ih => simpa [run, e] using ih

/-- Reusing a particular derivation requires exactly the dependencies
it traversed, including those on unsuccessful paths. No extra reads
are required of unentered continuations. -/
theorem Runs.replay_iff (h : Runs w r p f) :
    Resumes v f g ↔ Current v r ∧ Preserves w v p ∧ Runs v r p g := by
  induction h generalizing g with
  | done =>
    constructor
    · intro t; cases t with | keep c => exact ⟨c, trivial, .done⟩
    · rintro ⟨c, _, t⟩; cases t; exact .keep c
  | failed =>
    constructor
    · intro t; cases t with | still c => exact ⟨c, trivial, .failed⟩
    · rintro ⟨c, _, t⟩; cases t; exact .still c
  | fork _ _ l h =>
    constructor
    · intro t
      cases t with
      | pair x y =>
        obtain ⟨c, a, i⟩ := l.mp x
        obtain ⟨_, b, j⟩ := h.mp y
        exact ⟨c, ⟨a,b⟩, .fork i j⟩
    · rintro ⟨c, ⟨a,b⟩, t⟩
      cases t with
      | fork x y => exact .pair (l.mpr ⟨c,a,x⟩) (h.mpr ⟨c,b,y⟩)
  | stop e =>
    constructor
    · intro t
      cases t with
      | wake c h => exact ⟨c, by simp [Preserves, e], h⟩
    · rintro ⟨c, _, h⟩; exact .wake c h
  | @reply r q a f k e _ ih =>
    rw [ih, current_cons]
    constructor
    · rintro ⟨⟨he, c⟩, safe, t⟩
      refine ⟨c, ?_, .reply he t⟩
      intro b hb
      obtain rfl := Option.some.inj (e.symm.trans hb)
      exact ⟨he, safe⟩
    · rintro ⟨c, safe, t⟩
      obtain ⟨he, h⟩ := safe a e
      refine ⟨⟨he,c⟩, h, ?_⟩
      cases t with
      | stop m => simp [he] at m
      | reply m u =>
        obtain rfl := Option.some.inj (he.symm.trans m)
        exact u

theorem Runs.reusable (h : Runs w r p f) :
    (∃ next, Resumes v f next) ↔ Current v r ∧ Preserves w v p := by
  constructor
  · rintro ⟨_, replay⟩
    obtain ⟨c, safe, _⟩ := h.replay_iff.mp replay
    exact ⟨c,safe⟩
  · rintro ⟨c, safe⟩
    obtain ⟨g, fresh⟩ := realizes v r p
    exact ⟨g,h.replay_iff.mpr ⟨c,safe,fresh⟩⟩

/-- Two empty answer bags, only one of them usable after the edit.
The branch that used to fail has a positive answer in the new world. -/
theorem hidden_failure :
    let old : Known (fun _ : Unit => Bool) := fun _ => some false
    let more : Known (fun _ : Unit => Bool) := fun _ => some true
    let client : Program Unit (fun _ => Bool) Bool :=
      .ask () (fun x => if x then .ret true else .fail)
    ∃ a b : Tree Unit (fun _ => Bool) Bool,
      Runs old [] .fail a ∧ Runs old [] client b ∧ visible a = visible b ∧
      Resumes more a a ∧ (¬ ∃ f, Resumes more b f) ∧
      run more client = {.answer true} := by
  intro old more client
  have h : Runs old [] client (.noneLeft [⟨(),false⟩]) := by
    apply Runs.reply (a := false) rfl
    exact .failed
  refine ⟨_, _, .failed, h, rfl, .still (by simp [Current]), ?_, ?_⟩
  · rw [h.reusable]
    simp [client, Preserves, old, more]
  · rfl

/-- A changed read need not change the answer: one can still owe
a recheck even if the answer will turn out to be the same. -/
theorem constant_result :
    let old : Known (fun _ : Unit => Bool) := fun _ => some false
    let more : Known (fun _ : Unit => Bool) := fun _ => some true
    let client : Program Unit (fun _ => Bool) Bool := .ask () (fun _ => .ret true)
    run old client = run more client ∧
      ∀ t, Runs old [] client t → ¬ ∃ f, Resumes more t f := by
  intro old more client
  refine ⟨rfl, ?_⟩
  intro t h
  rw [h.reusable]
  simp [client, Preserves, old, more]

end Mettapedia.Languages.MeTTa.Relay.RequestFrontier
