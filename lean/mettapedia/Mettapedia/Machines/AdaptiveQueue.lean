module

public import Mettapedia.Machines.AdaptiveSlice
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Multiset.AddSub

/-!
# Branches that are computed ahead and take their turns afterwards

The branches of a search take turns. Whoever uses it can stop it after any number of turns, look at
its branches, change the store that they read, give some of them up, and let it go on.

Some turns are *quiet*: the branch goes on alone and delivers nothing. Then something faster may
find out at once where the next turns lead. The branch has its result early, but it must not
overtake the others, and the number of turns is seen. So it owes the turns: it takes them one by
one in its place in the queue, and goes on when the last one is paid. If somebody looks at the
branch before that, it makes the turns that it has paid after all, from the beginning.

## What is proved

* `observation`: whatever is computed ahead, and whenever it is settled, the search looks at each
  moment like the one that makes every turn itself: the same branches in the same order and in the
  same states, the same answers, the same reads, the same number of turns.
* `settled`: it can be made plain at any time, and then it is the plain search.
* `follows`: it never gets stuck. Everything that can happen to the plain search can happen to it,
  whatever it owes.
* `vain_le`: with the policy `thrifty b c` the steps that were computed in vain, and all that is
  still owed, are together at most `b + (c + 3) * T` after `T` turns. `sharp`: up to three steps
  this is reached for every `T`. `waiting_is_needed`: without the waiting no factor is enough.
* `redone_le`: at most as many turns are made a second time as were taken at all.
* `rounds`: while all branches owe more than `r` turns, `r` rounds leave them in their order. So these
  turns can be paid at once.

## What is assumed

`Search.turn` is all that a branch does in its turn, and it depends on the store only through what
it reads. What is found ahead is right, the number of turns included (`Move.ahead`). The store may
change under a debt only if the turns that are still owed read the same in the new one
(`Move.change`); otherwise it is settled before. It is settled with a store in which the paid turns
read the same as they did (`Move.settle`), and before the branch is given up (`Move.drop`).
`Controls` shows what goes wrong without these three.

## What is not covered

The unit is a turn. What a turn costs, how long it takes to find something ahead and to get ready
for it, is not counted, nor is a settlement that is interrupted and begun again.

## Related

`AdaptiveTurns`: one branch, and what is still right of it when each of its turns meets another store.
`AttemptsOnCredit`: attempts that share an account instead of waiting, for one machine without a queue.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AdaptiveQueue

open ReadOnlyQuery

variable {State Key Value Answer : Type}

/-! ## The search that makes every turn itself -/

/-- What a turn leaves: the branches that go on, and what is delivered. -/
structure Turn (State Answer : Type) where
  rest : List State
  out : List Answer
  deriving DecidableEq

/-- The branch goes on alone and delivers nothing. -/
def Turn.quiet : Turn State Answer → Option State
  | ⟨[s], []⟩ => some s
  | _ => none

theorem Turn.quiet_iff {t : Turn State Answer} {s : State} :
    t.quiet = some s ↔ t = ⟨[s], []⟩ := by
  rcases t with ⟨_ | ⟨a, _ | _⟩, _ | _⟩ <;> simp [Turn.quiet]

/-- What a branch does in its turn. What it reads next may depend on what it has read. -/
structure Search (State Key Value Answer : Type) where
  turn : State → Program Key Value (Turn State Answer)

/-- Where a turn puts the branches that go on. It does not look at them, and loses none. -/
structure Discipline where
  place : {B : Type} → List B → List B → List B
  natural : ∀ {B C : Type} (f : B → C) (new rest : List B),
    (place new rest).map f = place (new.map f) (rest.map f)
  complete : ∀ {B : Type} (new rest : List B), (place new rest).Perm (new ++ rest)

/-- Behind the others. -/
def Discipline.fair : Discipline :=
  ⟨fun new rest => rest ++ new, by simp, fun _ _ => List.perm_append_comm⟩

/-- In front of the others. -/
def Discipline.depth : Discipline :=
  ⟨fun new rest => new ++ rest, by simp, fun _ _ => .refl _⟩

theorem Discipline.sum_place (D : Discipline) {B : Type} (f : B → ℕ) (new rest : List B) :
    ((D.place new rest).map f).sum = (new.map f).sum + (rest.map f).sum := by
  rw [((D.complete new rest).map f).sum_eq, List.map_append, List.sum_append]

/-- A search as it is seen. -/
structure Seen (State Key Value Answer : Type) where
  store : Key → Value
  queue : List State
  out : List Answer
  read : Multiset (Key × Value)
  turns : ℕ

/-- What can happen to a search. -/
inductive Event (Key Value : Type)
  /-- The branch in front takes a turn. -/
  | turn (D : Discipline)
  | change (σ : Key → Value)
  /-- The branch in this place is given up. What it has read stays read. -/
  | drop (i : ℕ)

namespace Search

variable (S : Search State Key Value Answer)

def after : Event Key Value → Seen State Key Value Answer → Option (Seen State Key Value Answer)
  | .turn D, x => match x.queue with
    | [] => none
    | s :: rest =>
      let o := run x.store (S.turn s)
      some ⟨x.store, D.place o.answer.rest rest, x.out ++ o.answer.out, x.read + o.reads, x.turns + 1⟩
  | .change σ, x => some { x with store := σ }
  | .drop i, x => if i < x.queue.length then some { x with queue := x.queue.eraseIdx i } else none

def play : List (Event Key Value) → Seen State Key Value Answer → Option (Seen State Key Value Answer)
  | [], x => some x
  | e :: es, x => (S.after e x).bind (play es)

/-! ## Quiet turns in a row -/

/-- One branch, as long as its turns are quiet. -/
def alone : AdaptiveSlice.Machine State State Key Value :=
  ⟨id, fun s => map Turn.quiet (S.turn s)⟩

/-- In the store `σ` the next `n` turns of `s` are quiet, lead to `t` and read `r`. -/
def Leads (σ : Key → Value) (n : ℕ) (s t : State) (r : Reads Key Value) : Prop :=
  S.alone.observe σ n s = ⟨(t, n), r⟩

variable {S} {σ ρ base : Key → Value} {n m paid left : ℕ} {s t u call value : State}
  {r r' : Reads Key Value}

theorem leads_zero : S.Leads σ 0 s t r ↔ t = s ∧ r = [] := by
  simp [Leads, AdaptiveSlice.Machine.observe, AdaptiveSlice.Machine.slice, run, eq_comm]

theorem leads_succ : S.Leads σ (n + 1) s t r ↔ ∃ u r₁ r₂,
    run σ (S.turn s) = ⟨⟨[u], []⟩, r₁⟩ ∧ S.Leads σ n u t r₂ ∧ r = r₁ ++ r₂ := by
  have one : S.alone.observe σ (n + 1) s =
      match (run σ (S.turn s)).answer.quiet with
      | none => ⟨(s, 0), (run σ (S.turn s)).reads⟩
      | some u => ⟨((S.alone.observe σ n u).answer.1, (S.alone.observe σ n u).answer.2 + 1),
          (run σ (S.turn s)).reads ++ (S.alone.observe σ n u).reads⟩ := by
    rw [AdaptiveSlice.Machine.observe, AdaptiveSlice.Machine.slice, run_bind]
    simp only [alone, run_map]
    cases (run σ (S.turn s)).answer.quiet with
    | none => simp [run]
    | some u => simp only [run_map]; rfl
  unfold Leads
  rw [one]
  rcases run σ (S.turn s) with ⟨a, r₁⟩
  rcases q : a.quiet with _ | u
  · refine ⟨fun no => by simp at no, ?_⟩
    rintro ⟨u, _, _, eq, -⟩
    cases eq
    simp [Turn.quiet] at q
  · obtain rfl := Turn.quiet_iff.mp q
    constructor
    · intro eq
      rcases o : S.alone.observe σ n u with ⟨⟨v, k⟩, r₂⟩
      simp only [o, Observation.mk.injEq, Prod.mk.injEq, Nat.add_right_cancel_iff] at eq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
      exact ⟨u, r₁, r₂, rfl, o, rfl⟩
    · rintro ⟨u', _, r₂, eq, more, rfl⟩
      cases eq
      simp only [more]

theorem Leads.append (first : S.Leads σ n s u r) (next : S.Leads σ m u t r') :
    S.Leads σ (n + m) s t (r ++ r') := by
  induction n generalizing s r with
  | zero =>
    obtain ⟨rfl, rfl⟩ := leads_zero.mp first
    simpa using next
  | succ n ih =>
    obtain ⟨v, r₁, r₂, one, more, rfl⟩ := leads_succ.mp first
    rw [Nat.add_right_comm, List.append_assoc]
    exact leads_succ.mpr ⟨v, r₁, _, one, ih more, rfl⟩

theorem Leads.agrees (ok : S.Leads σ n s t r) : Agrees σ r := by
  have all := run_agrees σ (S.alone.slice n s)
  unfold Leads AdaptiveSlice.Machine.observe at ok
  rwa [ok] at all

/-- Where the reads are the same, the turns are the same. -/
theorem Leads.elsewhere (ok : S.Leads σ n s t r) (same : Agrees ρ r) : S.Leads ρ n s t r := by
  unfold Leads at ok ⊢
  rw [← ok]
  exact S.alone.validated (by rwa [ok])

end Search

/-! ## The search that computes ahead -/

/-- A branch stands in a state, or it owes turns. In the store `base` the `paid + left + 1` turns
from `call` on are quiet and lead to `value`, and the first `paid` of them have been taken. -/
inductive Branch (State Key Value : Type)
  | here (s : State)
  | owing (call : State) (base : Key → Value) (paid left : ℕ) (value : State)

namespace Branch

def owed : Branch State Key Value → ℕ
  | .here _ => 0
  | .owing _ _ _ left _ => left + 1

def paid : Branch State Key Value → ℕ
  | .here _ => 0
  | .owing _ _ paid _ _ => paid

def debts : Branch State Key Value → ℕ
  | .here _ => 0
  | .owing .. => 1

end Branch

/-- The search that computes ahead, and its account. -/
structure Running (State Key Value Answer : Type) where
  store : Key → Value
  queue : List (Branch State Key Value)
  out : List Answer
  /-- What was read, except by those that still owe. -/
  noted : Multiset (Key × Value)
  turns : ℕ
  /-- The turn from which on there may be another attempt. -/
  again : ℕ
  /-- The steps that were computed in vain. -/
  vain : ℕ
  /-- The turns that were made a second time. -/
  redone : ℕ

namespace Running

def start (σ : Key → Value) (ss : List State) : Running State Key Value Answer :=
  ⟨σ, ss.map .here, [], 0, 0, 0, 0, 0⟩

variable (x : Running State Key Value Answer)

def owed : ℕ := (x.queue.map Branch.owed).sum
def paid : ℕ := (x.queue.map Branch.paid).sum
def debts : ℕ := (x.queue.map Branch.debts).sum

end Running

/-- When an attempt may be made, and how long the next one has to wait. -/
structure Policy where
  /-- In turn `T`, with `owed` turns owed and no attempt before `again`: may one take `n` steps? -/
  admits : (T again owed n : ℕ) → Prop
  /-- After `n` steps in vain the next one may be made from `later` on. -/
  waits : (T again n later : ℕ) → Prop

/-- With an attempt that may take `n` steps, at most `b + c * T` turns are owed in turn `T`. After `n`
steps in vain there is no attempt for at least `n / 2` turns. It may be more: that only prevents
attempts. -/
def Policy.thrifty (b c : ℕ) : Policy :=
  ⟨fun T again owed n => again ≤ T ∧ owed + n ≤ b + c * T,
   fun T again n later => max again T + n / 2 ≤ later⟩

namespace Search

variable (S : Search State Key Value Answer)

/-- The state in which a branch is seen. -/
def now : Branch State Key Value → State
  | .here s => s
  | .owing call base paid _ _ => (S.alone.observe base paid call).answer.1

/-- What it has read in the turns that it has paid. -/
def had : Branch State Key Value → Reads Key Value
  | .here _ => []
  | .owing call base paid _ _ => (S.alone.observe base paid call).reads

/-- The turns that it still owes read the same in the store `σ`. -/
def Stands (σ : Key → Value) : Branch State Key Value → Prop
  | .here _ => True
  | .owing call base paid left _ =>
    Agrees σ (S.alone.observe base (left + 1) (S.alone.observe base paid call).answer.1).reads

def view (x : Running State Key Value Answer) : Seen State Key Value Answer :=
  ⟨x.store, x.queue.map S.now, x.out, x.noted + (x.queue.flatMap S.had : List (Key × Value)), x.turns⟩

/-- The branch in front takes its turn itself. -/
def own (x : Running State Key Value Answer) (D : Discipline) (s : State)
    (rest : List (Branch State Key Value)) : Running State Key Value Answer :=
  let o := run x.store (S.turn s)
  { x with
    queue := D.place (o.answer.rest.map .here) rest
    out := x.out ++ o.answer.out
    noted := x.noted + o.reads
    turns := x.turns + 1 }

/-- The branch in front owes, and pays one turn. With the last one it has the value, and what it has
read is noted. -/
def pay (x : Running State Key Value Answer) (D : Discipline) (rest : List (Branch State Key Value))
    (call : State) (base : Key → Value) (paid : ℕ) (value : State) :
    ℕ → Running State Key Value Answer
  | 0 => { x with
      queue := D.place [.here value] rest
      noted := x.noted + (S.alone.observe base (paid + 1) call).reads
      turns := x.turns + 1 }
  | left + 1 => { x with
      queue := D.place [.owing call base (paid + 1) left value] rest
      turns := x.turns + 1 }

/-- What the search that computes ahead can do. Only `settle` is not seen. -/
inductive Move (P : Policy) :
    Running State Key Value Answer → Option (Event Key Value) → Running State Key Value Answer → Prop
  | own {x} (D : Discipline) {s rest} (front : x.queue = .here s :: rest) :
      Move P x (some (.turn D)) (S.own x D s rest)
  /-- The same after an attempt that has found nothing in `n` steps. -/
  | fail {x} (D : Discipline) {s rest} (n later : ℕ) (front : x.queue = .here s :: rest)
      (admitted : P.admits (x.turns + 1) x.again x.owed n)
      (wait : P.waits (x.turns + 1) x.again n later) :
      Move P x (some (.turn D)) { S.own x D s rest with again := later, vain := x.vain + n }
  /-- An attempt has found where the next `n + 1` turns lead. The branch takes the first of them and
  owes the others. -/
  | ahead {x} (D : Discipline) {s rest n value r} (front : x.queue = .here s :: rest)
      (admitted : P.admits (x.turns + 1) x.again x.owed n)
      (found : S.Leads x.store (n + 1) s value r) :
      Move P x (some (.turn D)) (S.pay x D rest s x.store 0 value n)
  | pay {x} (D : Discipline) {call base paid left value rest}
      (front : x.queue = .owing call base paid left value :: rest) :
      Move P x (some (.turn D)) (S.pay x D rest call base paid value left)
  | change {x} (σ : Key → Value) (stand : ∀ b ∈ x.queue, S.Stands σ b) :
      Move P x (some (.change σ)) { x with store := σ }
  | drop {x before s rest} (there : x.queue = before ++ .here s :: rest) :
      Move P x (some (.drop before.length)) { x with queue := before ++ rest }
  /-- The branch makes the turns that it has paid, reading from a store in which they read the same,
  and owes nothing any more. -/
  | settle {x before call base paid left value rest} (ρ : Key → Value) (later : ℕ)
      (there : x.queue = before ++ .owing call base paid left value :: rest)
      (same : Agrees ρ (S.alone.observe base paid call).reads)
      (wait : P.waits x.turns x.again (left + 1) later) :
      Move P x none { x with
        queue := before ++ .here (S.alone.observe ρ paid call).answer.1 :: rest
        noted := x.noted + (S.alone.observe ρ paid call).reads
        again := later
        vain := x.vain + (left + 1)
        redone := x.redone + paid }

/-- Moves in a row, with the events that are seen. -/
inductive Runs (P : Policy) :
    Running State Key Value Answer → List (Event Key Value) → Running State Key Value Answer → Prop
  | nil (x) : Runs P x [] x
  | silent {x y z es} : S.Move P x none y → Runs P y es z → Runs P x es z
  | seen {x y z e es} : S.Move P x (some e) y → Runs P y es z → Runs P x (e :: es) z

/-! ## Nobody sees the difference -/

/-- What was found for the branch is right, and what the turns that it still owes read is still so. -/
def Right (σ : Key → Value) : Branch State Key Value → Prop
  | .here _ => True
  | .owing call base paid left value => ∃ t r r',
      S.Leads base paid call t r ∧ S.Leads base (left + 1) t value r' ∧ Agrees σ r'

def Good (x : Running State Key Value Answer) : Prop := ∀ b ∈ x.queue, S.Right x.store b

variable {S} {P : Policy} {D : Discipline} {σ ρ base : Key → Value} {n m paid left : ℕ}
  {s t u call value : State} {r r' : Reads Key Value} {rest new : List (Branch State Key Value)}
  {x y z : Running State Key Value Answer} {es es' : List (Event Key Value)}

theorem Leads.now (ok : S.Leads base paid call t r) :
    S.now (.owing call base paid left value) = t ∧ S.had (.owing call base paid left value) = r := by
  unfold Leads at ok
  simp [Search.now, had, ok]

theorem had_place : ((D.place new rest).flatMap S.had : Multiset (Key × Value)) =
    (new.flatMap S.had : List (Key × Value)) + (rest.flatMap S.had : List (Key × Value)) := by
  rw [Multiset.coe_add, Multiset.coe_eq_coe, ← List.flatMap_append]
  exact (D.complete new rest).flatMap_right S.had

theorem had_here (ss : List State) : (ss.map Branch.here).flatMap S.had = [] := by
  simp [List.flatMap_eq_nil_iff, had]

theorem now_here (ss : List State) : (ss.map Branch.here).map S.now = ss := by
  simp [Function.comp_def, Search.now]

/-- The next turn of a branch that owes. -/
theorem Right.turn (ok : S.Right σ (.owing call base paid left value)) : ∃ t u r r₁ r₂,
    S.Leads base paid call t r ∧ run σ (S.turn t) = ⟨⟨[u], []⟩, r₁⟩ ∧
      S.Leads base (paid + 1) call u (r ++ r₁) ∧ S.Leads base left u value r₂ ∧ Agrees σ r₂ := by
  obtain ⟨t, r, r', past, next, same⟩ := ok
  obtain ⟨u, r₁, r₂, one, more, rfl⟩ := leads_succ.mp next
  obtain ⟨here, later⟩ := (agrees_append _ _ _).mp same
  refine ⟨t, u, r, r₁, r₂, past, ?_, ?_, more, later⟩
  · rw [← one]
    exact run_eq_of_agrees base σ _ (by rwa [one])
  · exact past.append (leads_succ.mpr ⟨u, r₁, [], one, leads_zero.mpr ⟨rfl, rfl⟩, by simp⟩)

theorem pay_good (ok : S.Right x.store (.owing call base paid left value))
    (others : ∀ b ∈ rest, S.Right x.store b) : S.Good (S.pay x D rest call base paid value left) := by
  obtain ⟨t, u, r, r₁, r₂, -, -, next, more, same⟩ := ok.turn
  cases left with
  | zero =>
    intro b hb
    rcases List.mem_append.mp ((D.complete _ _).mem_iff.mp hb) with hb | hb
    · obtain rfl := List.mem_singleton.mp hb
      trivial
    · exact others b hb
  | succ left =>
    intro b hb
    rcases List.mem_append.mp ((D.complete _ _).mem_iff.mp hb) with hb | hb
    · obtain rfl := List.mem_singleton.mp hb
      exact ⟨u, _, r₂, next, more, same⟩
    · exact others b hb

theorem pay_seen (ok : S.Right x.store (.owing call base paid left value))
    (queue : x.queue.map S.now = S.now (.owing call base paid left value) :: rest.map S.now)
    (read : x.queue.flatMap S.had = S.had (.owing call base paid left value) ++ rest.flatMap S.had) :
    S.after (.turn D) (S.view x) = some (S.view (S.pay x D rest call base paid value left)) := by
  obtain ⟨t, u, r, r₁, r₂, past, one, next, more, -⟩ := ok.turn
  rw [past.now.1] at queue
  rw [past.now.2] at read
  simp only [view, after, queue, read, one]
  cases left with
  | zero =>
    obtain ⟨rfl, -⟩ := leads_zero.mp more
    unfold Leads at next
    simp only [pay, D.natural, had_place, next, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, Search.now, had, List.append_nil, ← Multiset.coe_add, Multiset.coe_nil,
      zero_add]
    congr 2
    ac_rfl
  | succ left =>
    simp only [pay, D.natural, had_place, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, next.now.1, next.now.2, List.append_nil, ← Multiset.coe_add]
    congr 2
    ac_rfl

theorem own_good (others : ∀ b ∈ rest, S.Right x.store b) : S.Good (S.own x D s rest) := by
  intro b hb
  rcases List.mem_append.mp ((D.complete _ _).mem_iff.mp hb) with hb | hb
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
    trivial
  · exact others b hb

theorem own_seen (front : x.queue = .here s :: rest) :
    S.after (.turn D) (S.view x) = some (S.view (S.own x D s rest)) := by
  simp only [view, after, front, own, List.map_cons, D.natural, now_here, had_place, had_here,
    List.flatMap_cons, Search.now, had, List.nil_append, Multiset.coe_nil, zero_add]
  congr 2
  ac_rfl

theorem Move.good {e : Option (Event Key Value)} (m : S.Move P x e y) (ok : S.Good x) : S.Good y := by
  cases m with
  | own D front => exact own_good fun b hb => ok b (front ▸ List.mem_cons_of_mem _ hb)
  | fail D n later front => exact own_good fun b hb => ok b (front ▸ List.mem_cons_of_mem _ hb)
  | ahead D front _ found =>
    exact pay_good ⟨_, [], _, leads_zero.mpr ⟨rfl, rfl⟩, found, found.agrees⟩
      fun b hb => ok b (front ▸ List.mem_cons_of_mem _ hb)
  | pay D front =>
    exact pay_good (ok _ (front ▸ List.mem_cons_self)) fun b hb => ok b (front ▸ List.mem_cons_of_mem _ hb)
  | change σ stand =>
    intro b hb
    cases b with
    | here s => trivial
    | owing call base paid left value =>
      obtain ⟨t, r, r', past, next, -⟩ := ok _ hb
      have same := stand _ hb
      unfold Leads at past next
      simp only [Stands, past, next] at same
      exact ⟨t, r, r', past, next, same⟩
  | drop there =>
    intro b hb
    refine ok b (there ▸ ?_)
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    tauto
  | settle ρ later there =>
    intro b hb
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact ok b (there ▸ by simp [hb])
    · trivial
    · exact ok b (there ▸ by simp [hb])

theorem Move.seen {e : Event Key Value} (m : S.Move P x (some e) y) (ok : S.Good x) :
    S.after e (S.view x) = some (S.view y) := by
  cases m with
  | own D front => exact own_seen front
  | fail D n later front => exact own_seen front
  | ahead D front admitted found =>
    rename_i s rest n value r
    have first : S.Leads x.store 0 s s [] := leads_zero.mpr ⟨rfl, rfl⟩
    refine pay_seen ⟨_, [], _, first, found, found.agrees⟩ ?_ ?_
    · rw [front, List.map_cons, first.now.1]; rfl
    · rw [front, List.flatMap_cons, first.now.2]; rfl
  | pay D front => exact pay_seen (ok _ (front ▸ List.mem_cons_self)) (by rw [front]; rfl) (by rw [front]; rfl)
  | change σ stand => rfl
  | drop there =>
    simp [after, view, there, had, List.eraseIdx_append_of_length_le]

theorem Move.unseen (m : S.Move P x none y) (ok : S.Good x) : S.view y = S.view x := by
  cases m with
  | settle ρ later there same wait =>
    rename_i call base paid left value rest
    obtain ⟨t, r, r', past, -, -⟩ := ok (.owing call base paid left value) (there ▸ by simp)
    have here := past
    unfold Leads at here
    rw [here] at same
    have again := past.elsewhere same
    unfold Leads at again
    simp only [view, there, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
      here, again, Search.now, had, List.nil_append, ← Multiset.coe_add]
    congr 1
    ac_rfl

/-- **Computing ahead is not seen.** -/
theorem observation (h : S.Runs P x es y) (ok : S.Good x) :
    S.Good y ∧ S.play es (S.view x) = some (S.view y) := by
  induction h with
  | nil => exact ⟨ok, rfl⟩
  | silent m _ ih =>
    have := ih (m.good ok)
    rwa [m.unseen ok] at this
  | seen m _ ih =>
    refine ⟨(ih (m.good ok)).1, ?_⟩
    rw [play, m.seen ok]
    exact (ih (m.good ok)).2

theorem start_good (σ : Key → Value) (ss : List State) :
    S.Good (.start σ ss : Running State Key Value Answer) := by
  intro b hb
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
  trivial

theorem start_seen (σ : Key → Value) (ss : List State) :
    S.view (.start σ ss : Running State Key Value Answer) = ⟨σ, ss, [], 0, 0⟩ := by
  simp only [view, Running.start, now_here, had_here, Multiset.coe_nil, zero_add]

/-! ## It can always go on -/

theorem Runs.trans (first : S.Runs P x es y) (next : S.Runs P y es' z) : S.Runs P x (es ++ es') z := by
  induction first with
  | nil => exact next
  | silent m _ ih => exact .silent m (ih next)
  | seen m _ ih => exact .seen m (ih next)

/-- Whoever wants to look at the branches can have them all settled. What is then there is the plain
search itself. -/
theorem settled (patient : ∀ T again n, ∃ later, P.waits T again n later) (ok : S.Good x) :
    ∃ y, S.Runs P x [] y ∧ S.view y = S.view x ∧
      y.queue = (S.view x).queue.map .here ∧ y.noted = (S.view x).read := by
  suffices all : ∀ (rest : List (Branch State Key Value)) (ss : List State)
      (x : Running State Key Value Answer), x.queue = ss.map .here ++ rest → S.Good x →
      ∃ y ss', S.Runs P x [] y ∧ y.queue = List.map Branch.here ss' by
    obtain ⟨y, ss, runs, plain⟩ := all x.queue [] x rfl ok
    have same : S.view y = S.view x := (Option.some.inj (observation runs ok).2).symm
    refine ⟨y, runs, same, ?_, ?_⟩
    · rw [← same, plain]
      simp only [view, plain, now_here]
    · rw [← same]
      simp only [view, plain, had_here, Multiset.coe_nil, add_zero]
  intro rest
  induction rest with
  | nil => exact fun ss x eq _ => ⟨x, ss, .nil x, by simpa using eq⟩
  | cons b rest ih =>
    intro ss x eq ok
    cases b with
    | here s => exact ih (ss ++ [s]) x (by simp [eq]) ok
    | owing call base paid left value =>
      obtain ⟨later, wait⟩ := patient x.turns x.again (left + 1)
      have m : S.Move P x none _ := .settle base later eq (run_agrees _ _) wait
      obtain ⟨y, ss', runs, plain⟩ :=
        ih (ss ++ [(S.alone.observe base paid call).answer.1]) _ (by simp) (m.good ok)
      exact ⟨y, ss', .silent m runs, plain⟩

/-- **Nothing is lost.** Whatever can happen to the plain search can happen to this one, whatever it
owes. -/
theorem follows (patient : ∀ T again n, ∃ later, P.waits T again n later) (ok : S.Good x)
    {w : Seen State Key Value Answer} (can : S.play es (S.view x) = some w) :
    ∃ y, S.Runs P x es y ∧ S.view y = w := by
  suffices plain : ∀ (es : List (Event Key Value)) (ss : List State)
      (x : Running State Key Value Answer), x.queue = ss.map .here →
      S.play es (S.view x) = some w → ∃ y, S.Runs P x es y ∧ S.view y = w by
    obtain ⟨y, first, same, queue, -⟩ := settled patient ok
    obtain ⟨z, next, eq⟩ := plain es _ y queue (by rwa [same])
    exact ⟨z, first.trans next, eq⟩
  intro es
  induction es with
  | nil => exact fun ss x _ can => ⟨x, .nil x, Option.some.inj can⟩
  | cons e es ih =>
    intro ss x queue can
    have good : S.Good x := by
      intro b hb
      rw [queue] at hb
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
      trivial
    suffices one : ∃ y ss', S.Move P x (some e) y ∧ y.queue = List.map Branch.here ss' by
      obtain ⟨y, ss', m, queue'⟩ := one
      rw [play, m.seen good] at can
      obtain ⟨z, next, eq⟩ := ih ss' y queue' can
      exact ⟨z, .seen m next, eq⟩
    cases e with
    | turn D =>
      cases ss with
      | nil => simp [play, after, view, queue] at can
      | cons s ss => exact ⟨_, _, .own D queue, (D.natural Branch.here _ _).symm⟩
    | change σ =>
      refine ⟨_, ss, .change σ fun b hb => ?_, queue⟩
      rw [queue] at hb
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
      trivial
    | drop i =>
      by_cases short : i < ss.length
      · have eq : ss = ss.take i ++ ss[i] :: ss.drop (i + 1) := by simp
        have m := Move.drop (S := S) (P := P) (x := x) (before := (ss.take i).map .here) (s := ss[i])
          (rest := (ss.drop (i + 1)).map .here) 
          (by rw [queue, ← List.map_cons (f := Branch.here), ← List.map_append, ← eq])
        rw [List.length_map, List.length_take, Nat.min_eq_left short.le] at m
        exact ⟨_, ss.take i ++ ss.drop (i + 1), m, by simp⟩
      · simp [play, after, view, queue, short] at can

/-! ## What is computed in vain -/

theorem Move.redone {e : Option (Event Key Value)} (m : S.Move P x e y)
    (le : x.redone + x.paid ≤ x.turns) : y.redone + y.paid ≤ y.turns := by
  cases m with
  | own D front | fail D n later front =>
    simp [Running.paid, front, Search.own, D.sum_place, Function.comp_def, Branch.paid] at le ⊢
    omega
  | @ahead D s rest n value r front =>
    cases n <;> simp [Running.paid, front, Search.pay, D.sum_place, Branch.paid] at le ⊢ <;> omega
  | @pay D call base paid left value rest front =>
    cases left <;> simp [Running.paid, front, Search.pay, D.sum_place, Branch.paid] at le ⊢ <;> omega
  | change => exact le
  | drop there | settle _ _ there =>
    simp [Running.paid, there, Branch.paid] at le ⊢
    omega

/-- The debts and the lost steps are covered by the waits, by one step for each turn, and by what the
last attempts were admitted for. -/
def Covered (b c : ℕ) (x : Running State Key Value Answer) : Prop :=
  x.vain + x.debts ≤ 2 * x.again + x.turns ∧ x.vain + x.owed ≤ b + c * x.turns + 3 * x.turns

theorem Move.covered {b c : ℕ} {e : Option (Event Key Value)} (m : S.Move (.thrifty b c) x e y)
    (ok : Covered b c x) : Covered b c y := by
  obtain ⟨waited, total⟩ := ok
  unfold Covered
  cases m with
  | own D front =>
    simp [Running.debts, Running.owed, front, Search.own, D.sum_place, Function.comp_def,
      Branch.debts, Branch.owed, Nat.mul_add] at waited total ⊢
    omega
  | fail D n later front admitted wait =>
    simp [Policy.thrifty, Running.debts, Running.owed, front, Search.own, D.sum_place,
      Function.comp_def, Branch.debts, Branch.owed, Nat.mul_add] at waited total admitted wait ⊢
    omega
  | @ahead D s rest n value r front admitted =>
    cases n <;>
      simp [Policy.thrifty, Running.debts, Running.owed, front, Search.pay, D.sum_place,
        Branch.debts, Branch.owed, Nat.mul_add] at waited total admitted ⊢ <;> omega
  | @pay D call base paid left value rest front =>
    cases left <;>
      simp [Running.debts, Running.owed, front, Search.pay, D.sum_place, Branch.debts, Branch.owed,
        Nat.mul_add] at waited total ⊢ <;> omega
  | change => exact ⟨waited, total⟩
  | drop there =>
    simp [Running.debts, Running.owed, there, Branch.debts, Branch.owed] at waited total ⊢
    omega
  | settle _ _ there _ wait =>
    simp [Policy.thrifty, Running.debts, Running.owed, there, Branch.debts, Branch.owed]
      at waited total wait ⊢
    omega

/-- What every move keeps holds at the end. -/
theorem Runs.keep {K : Running State Key Value Answer → Prop}
    (one : ∀ {x e y}, S.Move P x e y → K x → K y) (h : S.Runs P x es y) : K x → K y := by
  induction h with
  | nil => exact id
  | silent m _ ih | seen m _ ih => exact fun k => ih (one m k)

/-- At most as many turns are made a second time as were taken at all. -/
theorem redone_le {ss : List State} (h : S.Runs P (.start σ ss) es y) :
    y.redone + y.paid ≤ y.turns :=
  h.keep (K := fun x => x.redone + x.paid ≤ x.turns) Move.redone
    (by simp [Running.start, Running.paid, Function.comp_def, Branch.paid])

/-- **The steps in vain stay a small part.** The same bound holds for them and for all that is still
owed, so it cannot be broken later by the debts of today. -/
theorem vain_le {b c : ℕ} {ss : List State} (h : S.Runs (.thrifty b c) (.start σ ss) es y) :
    y.vain + y.owed ≤ b + (c + 3) * y.turns := by
  have := (h.keep (K := Covered b c) Move.covered (by simp [Covered, Running.start, Running.debts,
    Running.owed, Function.comp_def, Branch.debts, Branch.owed])).2
  rw [Nat.add_mul]
  omega

theorem Runs.last {e : Event Key Value} (h : S.Runs P x es y) (m : S.Move P y (some e) z) :
    S.Runs P x (es ++ [e]) z := h.trans (.seen m (.nil z))

end Search

/-! ## Whole rounds at once -/

/-- The branch when it has paid `r` more of its turns. -/
def Branch.further (r : ℕ) : Branch State Key Value → Branch State Key Value
  | .here s => .here s
  | .owing call base paid left value => .owing call base (paid + r) (left - r) value

theorem Branch.further_zero : (Branch.further 0 : Branch State Key Value → _) = id := by
  funext b
  cases b <;> simp [further]

theorem Branch.further_succ (r : ℕ) (b : Branch State Key Value) :
    (b.further r).further 1 = b.further (r + 1) := by
  cases b <;> simp [further, Nat.add_assoc, Nat.sub_sub]

namespace Search

variable {S : Search State Key Value Answer} {P : Policy} {x : Running State Key Value Answer}

/-- Those in front pay one turn each and go behind the others. -/
theorem pay_each (bs rest : List (Branch State Key Value)) (queue : x.queue = bs ++ rest)
    (all : ∀ b ∈ bs, 1 < b.owed) :
    S.Runs P x (List.replicate bs.length (.turn .fair))
      { x with queue := rest ++ bs.map (.further 1), turns := x.turns + bs.length } := by
  induction bs generalizing x rest with
  | nil =>
    have same : ({ x with queue := rest ++ ([] : List (Branch State Key Value)).map (.further 1)
                          turns := x.turns + 0 } : Running State Key Value Answer) = x := by
      cases x
      simp_all
    rw [List.length_nil, same]
    exact .nil x
  | cons b bs ih =>
    cases b with
    | here s => simp [Branch.owed] at all
    | owing call base paid left value =>
      obtain ⟨left, rfl⟩ : ∃ l, left = l + 1 :=
        ⟨left - 1, by have := all _ List.mem_cons_self; simp [Branch.owed] at this; omega⟩
      have first : S.Move P x (some (.turn .fair)) _ := .pay .fair queue
      have more := ih (x := S.pay x .fair (bs ++ rest) call base paid value (left + 1))
        (rest ++ [.owing call base (paid + 1) left value]) (by simp [pay, Discipline.fair])
        fun b hb => all b (List.mem_cons_of_mem _ hb)
      have eq : ({ x with
            queue := rest ++ (Branch.owing call base paid (left + 1) value :: bs).map (.further 1)
            turns := x.turns + (bs.length + 1) } : Running State Key Value Answer) =
          { S.pay x .fair (bs ++ rest) call base paid value (left + 1) with
            queue := rest ++ [.owing call base (paid + 1) left value] ++ bs.map (.further 1)
            turns := (S.pay x .fair (bs ++ rest) call base paid value (left + 1)).turns + bs.length } := by
        simp [pay, Branch.further]
        omega
      rw [List.length_cons, eq]
      exact .seen first more

/-- **Whole rounds at once.** While all branches owe more than `r` turns, `r` rounds leave them in
their order, and each has paid `r` turns. -/
theorem rounds (r : ℕ) (all : ∀ b ∈ x.queue, r < b.owed) :
    S.Runs P x (List.replicate (r * x.queue.length) (.turn .fair))
      { x with queue := x.queue.map (.further r), turns := x.turns + r * x.queue.length } := by
  induction r with
  | zero => simpa [Branch.further_zero] using Runs.nil x
  | succ r ih =>
    have before := ih fun b hb => Nat.lt_of_succ_lt (all b hb)
    have last := pay_each (S := S) (P := P)
      (x := { x with queue := x.queue.map (.further r), turns := x.turns + r * x.queue.length })
      (x.queue.map (.further r)) [] (by simp) (by
        intro b hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        have := all c hc
        cases c <;> simp [Branch.further, Branch.owed] at this ⊢; omega)
    have both := before.trans last
    rw [List.length_map, List.replicate_append_replicate, ← Nat.succ_mul] at both
    have eq : ({ x with queue := x.queue.map (.further (r + 1)), turns := x.turns + (r + 1) * x.queue.length } :
        Running State Key Value Answer) =
        { x with
          queue := [] ++ (x.queue.map (.further r)).map (.further 1)
          turns := x.turns + r * x.queue.length + x.queue.length } := by
      simp [Function.comp_def, Branch.further_succ, Nat.succ_mul, Nat.add_assoc]
    rw [eq]
    exact both

end Search

/-! ## Examples -/

namespace Examples

open Search

/-- It counts down, and delivers the zero. -/
def countdown : Search ℕ Unit Unit ℕ :=
  ⟨fun
    | 0 => .pure ⟨[], [0]⟩
    | n + 1 => .pure ⟨[n], []⟩⟩

/-- A long branch and a quick one. The five turns of the long one are computed ahead in its first
turn. The quick answer comes in its place all the same, and four turns are still owed. -/
theorem quick_answer : ∃ y, countdown.Runs (.thrifty 256 4) (.start (fun _ => ()) [5, 0])
    [.turn .fair, .turn .fair] y ∧ y.out = [0] ∧ y.owed = 4 ∧ y.turns = 2 := by
  refine ⟨_, .seen (.ahead .fair (n := 4) (value := 0) (r := []) rfl ?_ ?_)
    (.seen (.own .fair rfl) (.nil _)), rfl, rfl, rfl⟩
  · simp [Policy.thrifty, Running.start, Running.owed, Branch.owed]
  · rfl

/-- It goes on for ever. -/
def forever : Search Unit Unit Unit Unit := ⟨fun _ => .pure ⟨[()], []⟩⟩

/-- An attempt of three steps in vain has to wait for one turn only. -/
theorem threes {b c : ℕ} (enough : 3 ≤ b) (T : ℕ) : ∃ y,
    forever.Runs (.thrifty b c) (.start (fun _ => ()) [()]) (List.replicate T (.turn .fair)) y ∧
      y.queue = [.here ()] ∧ y.turns = T ∧ y.vain = 3 * T ∧ y.again ≤ T + 1 := by
  induction T with
  | zero => exact ⟨_, .nil _, rfl, rfl, rfl, Nat.zero_le _⟩
  | succ T ih =>
    obtain ⟨y, runs, queue, turns, vain, again⟩ := ih
    have m : forever.Move (.thrifty b c) y _ _ := .fail .fair 3 (T + 2) queue
      (by simp only [Policy.thrifty, turns, Running.owed, queue, List.map_cons, List.map_nil,
        Branch.owed, List.sum_cons, List.sum_nil]; omega)
      (by simp only [Policy.thrifty, turns]; omega)
    rw [List.replicate_succ']
    exact ⟨_, runs.last m, rfl, by simp [own, turns], by simp only [vain]; omega, le_rfl⟩

/-- **The bound is reached**, up to three steps, for every number of turns. -/
theorem sharp {b c : ℕ} (enough : 3 ≤ b) (T : ℕ) : ∃ y,
    forever.Runs (.thrifty b c) (.start (fun _ => ()) [()]) (List.replicate (T + 1) (.turn .fair)) y ∧
      y.turns = T + 1 ∧ y.vain + 3 = b + (c + 3) * (T + 1) := by
  obtain ⟨y, runs, queue, turns, vain, again⟩ := threes (c := c) enough T
  have m : forever.Move (.thrifty b c) y _ _ :=
    .fail .fair (b + c * (T + 1)) (max y.again (T + 1) + (b + c * (T + 1)) / 2) queue
      (by simp only [Policy.thrifty, turns, Running.owed, queue, List.map_cons, List.map_nil,
        Branch.owed, List.sum_cons, List.sum_nil]; omega)
      (by simp only [Policy.thrifty, turns]; omega)
  rw [List.replicate_succ']
  refine ⟨_, runs.last m, by simp [own, turns], ?_⟩
  simp only [vain, Nat.add_mul]
  omega

/-- Attempts as long as with `thrifty b c`, but in every turn. -/
def restless (b c : ℕ) : Policy := ⟨fun T _ owed n => owed + n ≤ b + c * T, fun _ _ _ _ => True⟩

/-- **The waiting is needed.** Without it no factor is enough. -/
theorem waiting_is_needed (b k : ℕ) : ∃ es y,
    forever.Runs (restless b 1) (.start (fun _ => ()) [()]) es y ∧ k * y.turns < y.vain := by
  have all (T : ℕ) : ∃ es y, forever.Runs (restless b 1) (.start (fun _ => ()) [()]) es y ∧
      y.queue = [.here ()] ∧ y.turns = T ∧ T * T ≤ 2 * y.vain := by
    induction T with
    | zero => exact ⟨_, _, .nil _, rfl, rfl, Nat.zero_le _⟩
    | succ T ih =>
      obtain ⟨es, y, runs, queue, turns, vain⟩ := ih
      have m : forever.Move (restless b 1) y _ _ := .fail .fair (T + 1) 0 queue
        (by simp only [restless, turns, Running.owed, queue, List.map_cons, List.map_nil,
          Branch.owed, List.sum_cons, List.sum_nil]; omega) trivial
      refine ⟨_, _, runs.last m, rfl, by simp [own, turns], ?_⟩
      simp only [Nat.add_mul, Nat.mul_add]
      omega
  obtain ⟨es, y, runs, -, turns, vain⟩ := all (2 * k + 1)
  refine ⟨es, y, runs, ?_⟩
  rw [turns]
  simp only [Nat.add_mul, Nat.mul_add] at vain ⊢
  have : 2 * k * (2 * k) = 2 * (k * (2 * k)) := by rw [Nat.mul_assoc]
  omega

end Examples

namespace Controls

open Search

inductive Phase
  | first
  | second (b : Bool)
  | result (differ : Bool)
  deriving DecidableEq

open Phase

/-- It reads twice, and says whether the two were different. -/
def compare : Search Phase Unit Bool Bool :=
  ⟨fun
    | first => .read () fun b => .pure ⟨[second b], []⟩
    | second b => .read () fun c => .pure ⟨[result (b != c)], []⟩
    | result differ => .pure ⟨[], [differ]⟩⟩

def before (_ : Unit) := false
def later (_ : Unit) := true

/-- Both reads were computed ahead, and one of the two turns is paid. -/
def half : Running Phase Unit Bool Bool :=
  compare.pay (.start before [first]) .fair [] first before 0 (result false) 1

theorem half_good : compare.Good half := by
  refine pay_good ⟨first, [], [((), false), ((), false)], leads_zero.mpr ⟨rfl, rfl⟩, rfl, ?_⟩ (by simp)
  simp [Agrees, Running.start, before]

/-- A change that nobody checks: the turn that is still owed would read something else now, and the
branch comes to the wrong result. -/
theorem change_needs_a_check :
    ¬ compare.Stands later (.owing first before 1 0 (result false)) ∧
    (compare.view (compare.pay { half with store := later } .fair [] first before 1 (result false) 0)).queue
      = [result false] ∧
    (compare.play [.change later, .turn .fair] (compare.view half)).map (·.queue) = some [result true] := by
  refine ⟨fun same => ?_, rfl, rfl⟩
  exact absurd (same ((), false) (List.mem_singleton_self _)) (by simp [later])

/-- A branch that is given up while it owes: what it has read in the turn that it has paid is
forgotten. -/
theorem drop_needs_to_settle :
    (compare.view { half with queue := [] }).read = 0 ∧
    (compare.play [.drop 0] (compare.view half)).map (·.read) = some {((), false)} :=
  ⟨rfl, rfl⟩

/-- A settlement that reads what the store says today: the branch comes to a state in which it never
was. -/
theorem settle_needs_the_old_reads :
    (compare.alone.observe later 1 first).answer.1 = second true ∧
    compare.now (.owing first before 1 0 (result false)) = second false :=
  ⟨rfl, rfl⟩

end Controls

end Mettapedia.Machines.AdaptiveQueue
