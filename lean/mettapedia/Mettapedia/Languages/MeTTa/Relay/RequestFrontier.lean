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

@[simp] theorem current_append {w : Known R} {r s : Reads R} :
    Current w (r ++ s) ↔ Current w r ∧ Current w s := by
  simp [Current, or_imp, forall_and]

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

/-- The replies consumed on every path. A failed arm still contributes
its past reads, and a suspended request contributes no reply of its own. -/
def Tree.consumed : Tree Q R A → Reads R
  | .answer _ r | .noneLeft r | .wait _ _ r => r
  | .both l h => l.consumed ++ h.consumed

theorem Runs.current (h : Runs w r p f) (initial : Current w r) : Current w f.consumed := by
  induction h with
  | done | failed | stop => exact initial
  | fork _ _ l h => exact current_append.mpr ⟨l initial, h initial⟩
  | reply e _ next => exact next (current_cons.mpr ⟨e, initial⟩)

theorem Runs.keeps_read (h : Runs w r p f) : ∀ i ∈ r, i ∈ f.consumed := by
  induction h with
  | done | failed | stop => exact fun _ seen => seen
  | fork _ _ l _ => exact fun i seen => List.mem_append_left _ (l i seen)
  | reply _ _ next => exact fun i seen => next i (List.mem_cons_of_mem _ seen)

/-- This criterion uses the saved tree alone. No source program or
chosen enumeration of its possible replies is needed. -/
theorem Tree.resume_iff (f : Tree Q R A) (v : Known R) :
    (∃ next, Resumes v f next) ↔ Current v f.consumed := by
  induction f with
  | answer a r =>
    constructor
    · rintro ⟨_, h⟩
      cases h with | keep c => exact c
    · exact fun c => ⟨_, .keep c⟩
  | noneLeft r =>
    constructor
    · rintro ⟨_, h⟩
      cases h with | still c => exact c
    · exact fun c => ⟨_, .still c⟩
  | wait q k r =>
    constructor
    · rintro ⟨_, h⟩
      cases h with | wake c _ => exact c
    · intro c
      obtain ⟨_, run⟩ := realizes v r (.ask q k)
      exact ⟨_, .wake c run⟩
  | both l h il ih =>
    rw [Tree.consumed, current_append, ← il, ← ih]
    constructor
    · rintro ⟨_, t⟩
      cases t with | pair x y => exact ⟨⟨_, x⟩, ⟨_, y⟩⟩
    · rintro ⟨⟨_, x⟩, ⟨_, y⟩⟩
      exact ⟨_, .pair x y⟩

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

/-- Once a collector has no pending question, any permitted resumption
keeps every branch, including those with no returned row. -/
theorem Resumes.fixed (h : Resumes v f g) (closed : pending (visible f) = 0) : g = f := by
  induction h with
  | keep | still => rfl
  | wake => simp [pending, visible] at closed
  | @pair a b _ _ _ _ l h =>
    have parts : pending (visible a) = 0 ∧ pending (visible b) = 0 := by
      rw [visible, pending, Multiset.add_bind] at closed
      have sizes := congrArg Multiset.card closed
      rw [Multiset.card_add, Multiset.card_zero] at sizes
      exact ⟨Multiset.card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right sizes),
             Multiset.card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left sizes)⟩
    rw [l parts.1, h parts.2]

/-- Prior reads suffice to preserve a complete derivation on the new
server. Keeping only the visible answers would miss failed lookups. -/
theorem Runs.closed_iff (h : Runs w r p f) (closed : pending (visible f) = 0) :
    Current v f.consumed ↔ Current v r ∧ Runs v r p f := by
  constructor
  · intro valid
    obtain ⟨next, reuse⟩ := (f.resume_iff v).mpr valid
    obtain rfl := reuse.fixed closed
    obtain ⟨start, _, fresh⟩ := h.replay_iff.mp reuse
    exact ⟨start, fresh⟩
  · rintro ⟨start, fresh⟩
    exact fresh.current start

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

namespace Postings

/- A rule occurrence keeps its identity, body and binding context in
one common order. Each presentation can hide different occurrences.
Distinct occurrences can have the same instantiation or answer.
Terms and occurrences may carry binders. Matching stays in the
language, and the same match is used in both presentations. -/

variable {X I : Type}

def select (order : List I) (active : I → Bool) (fits : I → X → Bool) (x : X) :=
  order.filter fun i => active i && fits i x

theorem select_iff (order : List I) (was now : I → Bool) (fits : I → X → Bool) (x : X) :
    select order now fits x = select order was fits x ↔
      ∀ i ∈ order, now i ≠ was i → fits i x = false := by
  constructor
  · intro same i hi diff
    have mem : i ∈ select order now fits x ↔ i ∈ select order was fits x := by rw [same]
    cases a : now i <;> cases b : was i <;> simp [select, hi, a, b] at diff mem ⊢
    all_goals exact mem
  · intro clear
    apply List.filter_congr
    intro i hi
    by_cases same : now i = was i
    · rw [same]
    · simp [clear i hi same]

/-- A request returns both ordered selections and the effective call.
An unresolved input conversion leaves this request pending. -/
abbrev Reply (X I : Type) (_ : X) := X × List I × List I

def table (order : List I) (active : I → Bool) (fits : I → X → Bool)
    (convert : X → Option X) : Known (Reply X I) := fun x =>
  (convert x).map fun y => (y, select order active fits x, select order active fits y)

theorem retained_iff {order : List I} {was now : I → Bool} {fits : I → X → Bool}
    {before after : X → Option X} {p : Program X (Reply X I) A} {saved : Tree X (Reply X I) A}
    (prior : Runs (table order was fits before) [] p saved) :
    (∃ next, Resumes (table order now fits after) saved next) ↔
      ∀ use ∈ saved.consumed,
        after use.1 = some use.2.1 ∧
        ∀ i ∈ order, now i ≠ was i → fits i use.1 = false ∧ fits i use.2.1 = false := by
  rw [Tree.resume_iff]
  have seen := prior.current (by simp [Current])
  unfold Current
  apply forall_congr'
  rintro ⟨x, y, l, r⟩
  apply forall_congr'
  intro occurs
  have old := seen _ occurs
  simp [table] at old
  obtain ⟨_, rfl, rfl⟩ := old
  simp [table, select_iff, forall_and]

section Controls

-- A raw 0 becomes a 1. Two different occurrences share the key 2.
-- The third request has no conversion until the next edition.
private abbrev Row := Nat × Bool
private def rows : List Row := [(1,false), (2,false), (2,true), (7,false)]
private def accepts (i : Row) (x : Nat) := i.1 == x
private def installed (i : Row) := i == (2,false)
private def normalize (x : Nat) : Option Nat := some (if x == 0 then 1 else x)
private def prior (x : Nat) := if x == 4 then none else normalize x
private def readThree : Program Nat (Reply Nat Row) Nat :=
  .ask 0 fun _ => .ask 2 fun _ => .ask 4 fun y => .ret y.1
private def waiting : Tree Nat (Reply Nat Row) Nat :=
  .wait 4 (fun y => .ret y.1)
    [⟨2, 2, [(2,false)], [(2,false)]⟩, ⟨0, 1, [], []⟩]

private theorem waiting_run : Runs (table rows installed accepts prior) [] readThree waiting := by
  apply Runs.reply (a := (1, [], [])) rfl
  apply Runs.reply (a := (2, [(2,false)], [(2,false)])) rfl
  exact .stop rfl

example : ∃ next, Resumes (table rows (fun i => installed i || i.1 == 7) accepts normalize)
    waiting next := by
  rw [retained_iff waiting_run]
  decide +kernel

example : ¬ ∃ next, Resumes (table rows (fun i => installed i || i.1 == 1) accepts normalize)
    waiting next := by
  rw [retained_iff waiting_run]
  decide +kernel

example : ¬ ∃ next, Resumes (table rows (fun i => i.1 == 2) accepts normalize) waiting next := by
  rw [retained_iff waiting_run]
  decide +kernel

end Controls

end Postings

end Mettapedia.Languages.MeTTa.Relay.RequestFrontier

#print axioms Mettapedia.Languages.MeTTa.Relay.RequestFrontier.Postings.retained_iff
