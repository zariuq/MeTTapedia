module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FilterWitness

/-!
# A shared world between successive answers

A predicate may ask its world a dependent question, return several
answers, or have no answers. The next alternative sees the world left by
the consumer of the previous answer. This matters even for the set of
Booleans returned by two ways of asking whether a filter kept anything.

The exact test for omitting an arbitrary suffix at a successful cut
uses only one-item probes. Each probe records the world at each reply
and sets the following world to an arbitrary constant. Ordinary reply
counts and the final world of a callback in isolation do not suffice.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.SharedFilter

open Mettapedia.Languages.MeTTa.Relay Handler

variable {Q A B S X : Type} {R : Q → Type}

abbrev Host (R : Q → Type) (S : Type) := (q : Q) → S → R q × S
abbrev Visit (S B : Type) := S → List B × S

def thenVisit (u v : Visit S B) : Visit S B := fun s =>
  let first := u s
  let next := v first.2
  (first.1 ++ next.1, next.2)

variable (h : Host R S)

/-- Run the consumer at each answer, before exploring the next branch.
A failed branch can have issued requests. Its changes stay visible. -/
def drive (k : A → Visit S B) : Program Q R A → Visit S B
  | .ret a => k a
  | .fail => fun s => ([],s)
  | .choose p q => thenVisit (drive k p) (drive k q)
  | .ask q next => fun s =>
      let r := h q s
      drive k (next r.1) r.2

theorem drive_bind (k : A → Program Q R X) (out : X → Visit S B) (p : Program Q R A) :
    drive h out (continueWith k p) = drive h (fun x => drive h out (k x)) p := by
  induction p with
  | ret | fail => rfl
  | choose p q ip iq => simp only [continueWith, drive, ip, iq]
  | ask q next ih => funext s; simp only [continueWith, drive, ih]

/-- At each answer, record its incoming state. A policy chooses how
the consumer returns control to the suspended producer. -/
def inspect (next : S → S) (p : Program Q R A) : Visit S S :=
  drive h (fun _ s => ([s], next s)) p

/-- All the answers of a discarded suffix are treated alike, but their
consumer can read and modify the world. The policy need only predict
the consumer's outgoing state on visits actually made. -/
theorem replay (next : S → S) (p : Program Q R A) (s : S) (k : Visit S B)
    (ok : ∀ t ∈ (inspect h next p s).1, (k t).2 = next t) :
    drive h (fun _ => k) p s =
      ((inspect h next p s).1.flatMap (fun t => (k t).1), (inspect h next p s).2) := by
  induction p generalizing s with
  | ret a =>
    have state := ok s (by simp [inspect, drive])
    simp [inspect, drive, ← state]
  | fail => simp [inspect, drive]
  | ask q f ih => exact ih (h q s).1 (h q s).2 ok
  | choose p q ip iq =>
    have expand : inspect h next (.choose p q) = thenVisit (inspect h next p) (inspect h next q) := rfl
    rw [expand] at ok ⊢
    simp only [thenVisit,List.mem_append] at ok
    have left := ip s (fun t ht => ok t (.inl ht))
    have right := iq (inspect h next p s).2 (fun t ht => ok t (.inr ht))
    simp only [drive,thenVisit,left,right,List.flatMap_append]

def QuietAt (p : Program Q R A) (s : S) :=
  ∀ t, inspect h (fun _ => t) p s = ([s], t)

theorem quiet_iff (p : Program Q R A) (s : S) :
    QuietAt h p s ↔ ∀ (B : Type) (k : Visit S B), drive h (fun _ => k) p s = k s := by
  constructor
  · intro test B k
    have probe := test (k s).2
    rw [replay h (fun _ => (k s).2) p s k, probe]
    · simp
    · simp [probe]
  · intro same t
    exact same S (fun u => ([u], t))

abbrev Predicate (X : Type) (R : Q → Type) := X → Program Q R Bool

variable (f : Predicate X R)

/-- An ordered selection returns all retained tuples. Each reply
determines whether its own input position is kept. -/
def select : List X → Program Q R (List X)
  | [] => .ret []
  | x :: xs => continueWith (fun b =>
      continueWith (fun ys => .ret (if b then x :: ys else ys)) (select xs)) (f x)

def first : List X → Program Q R Bool
  | [] => .ret false
  | x :: xs => continueWith (fun b => if b then .ret true else first xs) (f x)

/-- A local test for replacing the entire remaining selection by
one delivery after an earlier hit. The quantification over consumers
allows the sibling of a resumed branch to inspect the shared state. -/
theorem suffix_iff (s : S) :
    (∀ x, QuietAt h (f x) s) ↔ ∀ (xs : List X) (B : Type) (k : Visit S B),
      drive h (fun _ => k) (select f xs) s = k s := by
  constructor
  · intro tests xs B k
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [select,drive_bind]
      simp only [drive_bind,drive]
      exact ((quiet_iff h (f x) s).mp (tests x) B _).trans ih
  · intro all x
    apply (quiet_iff h (f x) s).mpr
    intro B k
    simpa only [select,drive_bind,drive] using all [x] B k


/-- Positions include earlier answers from the left branch. A request
retains a reply with exactly the type demanded by the host. -/
inductive At (k : A → Visit S B) : Program Q R A → S → Nat → A → S → Type where
  | here (a : A) (s : S) : At k (.ret a) s 0 a s
  | left {p q s i a t} : At k p s i a t → At k (.choose p q) s i a t
  | right {p q s i a t} :
      At k q (drive h k p s).2 i a t →
      At k (.choose p q) s ((drive h k p s).1.length + i) a t
  | ask {q next s i a t} :
      At k (next (h q s).1) (h q s).2 i a t → At k (.ask q next) s i a t

/-- Only change a continuation where the original evaluation actually
asks for it. In particular the left branch must leave the right
branch in the same initial world. -/
theorem replace (p : Program Q R A) (s : S) (k l : A → Visit S B)
    (same : ∀ i a t, At h k p s i a t → k a t = l a t) :
    drive h k p s = drive h l p s := by
  induction p generalizing s with
  | ret a => exact same 0 a s (.here a s)
  | fail => rfl
  | ask q f ih => exact ih _ _ (fun i a t path => same i a t (.ask path))
  | choose p q ip iq =>
    have left := ip s (fun i a t path => same i a t (.left path))
    have right := iq (drive h k p s).2 (fun i a t path => same _ a t (.right path))
    simp only [drive,thenVisit,← left,right]

def output (a : A) (s : S) : List A × S := ([a],s)

/-- A delivery has an occurrence-indexed explanation, even when two
branches deliver the same value. Forget the final world at that site. -/
theorem at_iff (p : Program Q R A) (s : S) (i : Nat) (a : A) :
    (drive h output p s).1[i]? = some a ↔ ∃ t, Nonempty (At h output p s i a t) := by
  induction p generalizing s i with
  | ret v =>
    cases i with
    | zero =>
      constructor
      · intro same
        have va : v = a := Option.some.inj same
        subst a
        exact ⟨s,⟨.here v s⟩⟩
      · rintro ⟨_,⟨path⟩⟩
        cases path
        rfl
    | succ i =>
      constructor
      · simp [drive,output]
      · rintro ⟨_,⟨path⟩⟩
        cases path
  | fail =>
    constructor
    · simp [drive]
    · rintro ⟨_,⟨path⟩⟩
      cases path
  | ask q f ih =>
    rw [drive, ih]
    constructor
    · rintro ⟨_,⟨path⟩⟩
      exact ⟨_,⟨.ask path⟩⟩
    · rintro ⟨_,⟨path⟩⟩
      cases path with
      | ask path => exact ⟨_,⟨path⟩⟩
  | choose p q ip iq =>
    simp only [drive,thenVisit]
    constructor
    · intro got
      by_cases small : i < (drive h output p s).1.length
      · rw [List.getElem?_append_left small] at got
        obtain ⟨_,⟨path⟩⟩ := (ip s i).mp got
        exact ⟨_,⟨.left path⟩⟩
      · have ge := le_of_not_gt small
        rw [List.getElem?_append_right ge] at got
        obtain ⟨t,⟨path⟩⟩ := (iq _ _).mp got
        exact ⟨t,⟨Nat.add_sub_of_le ge ▸ At.right (p := p) (s := s) path⟩⟩
    · rintro ⟨_,⟨path⟩⟩
      cases path with
      | left path =>
        have found := (ip _ _).mpr ⟨_,⟨path⟩⟩
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose]
        exact found
      | right path =>
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact (iq _ _).mpr ⟨_,⟨path⟩⟩

theorem possible (p : Program Q R A) (s : S) (a : A) :
    a ∈ (drive h output p s).1 ↔ ∃ i t, Nonempty (At h output p s i a t) := by
  simp only [List.mem_iff_getElem?, at_iff]

/-- At every reachable hit, each further callback passes the reset test.
The condition allows effects on the visit that found the first hit. -/
def Settles :=
  ∀ (x : X) (B : Type) (k : Bool → Visit S B) (s : S) (i : Nat) (t : S),
    At h k (f x) s i true t → ∀ y, QuietAt h (f y) t

theorem stop_early (ok : Settles h f) (xs : List X) (k : Bool → Visit S B) :
    drive h k (first f xs) = drive h (fun ys => k (!ys.isEmpty)) (select f xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [first,select,drive_bind,drive_bind]
    funext s
    apply replace
    intro i b t path
    cases b
    · simpa only [Bool.false_eq_true,ite_false,drive_bind,drive] using congrFun ih t
    · have settled := ok x B _ s i t path
      have skip := (suffix_iff h f t).mp settled xs B (k true)
      simp only [ite_true,drive_bind,drive]
      exact skip.symm


section Single

abbrev Tests (_ : X) := Bool

def read : Predicate X (@Tests X) := fun x => .ask x Program.ret

variable (respond : Host (@Tests X) S)

/-- Exactly the Quiet condition in the deterministic Relay program.
It makes no requirement that answering the winning request be pure. -/
def Fixed :=
  ∀ x s, (respond x s).1 = true → ∀ y, (respond y (respond x s).2).2 = (respond x s).2

theorem fixed_iff : Fixed respond ↔ Settles respond read := by
  constructor
  · intro ok x B k s i t path
    cases path with
    | ask got =>
      have hit : (respond x s).1 = true ∧ (respond x s).2 = t := by
        generalize (respond x s).1 = b at got ⊢
        generalize (respond x s).2 = u at got ⊢
        cases got
        exact ⟨rfl,rfl⟩
      rcases hit with ⟨hit,rfl⟩
      intro y u
      simp only [inspect,read,drive,ok x s hit y]
  · intro ok x s hit y
    have path : At respond output (read x) s 0 true (respond x s).2 := by
      apply At.ask
      simp only [hit]
      exact At.here _ _
    have test := ok x Bool output s 0 _ path y s
    exact List.cons.inj (congrArg Prod.fst test) |>.1

/-- Looking only at the two final observable results already forces
the full contextual condition in the single reply case. A two-element
input suffices to expose a violation. -/
theorem deterministic :
    (∀ (xs : List X) (s : S), drive respond output (first read xs) s =
      drive respond (fun ys => output (!ys.isEmpty)) (select read xs) s) ↔
      Fixed respond := by
  constructor
  · intro all x s hit y
    have eq := congrArg Prod.snd (all [x,y] s)
    simpa [first,select,read,continueWith,drive,output,hit] using eq.symm
  · intro fixed xs s
    exact congrFun (stop_early respond read ((fixed_iff respond).mp fixed) xs output) s

end Single

namespace Examples

/-- Offer presents a hit and a miss. Check reports whether it has
already been visited by any branch and then records this visit. -/
inductive Item where
  | offer | check

open Item
def visits : Host (@Tests Unit) Nat := fun _ n => (decide (0 < n), n+1)
def signal : Predicate Item (@Tests Unit)
  | offer => .choose (.ret true) (.ret false)
  | check => .ask () Program.ret

theorem every_call (x : Item) (s : Nat) :
    (drive visits output (signal x) s).1 ≠ [] := by
  cases x <;> simp [drive,signal,thenVisit,output]

theorem shared :
    drive visits output (first signal [offer,check]) 0 = ([true,false],1) ∧
    drive visits (fun ys => output (!ys.isEmpty)) (select signal [offer,check]) 0 =
      ([true,true],2) := by decide

/-- A callback can erase what its own consumer wrote. In isolation
it returns exactly once and leaves the initial world unchanged. -/
def clear : Host (@Tests Unit) Bool := fun _ _ => (false,false)
def erasing : Program Unit Tests Bool := .choose (.ret true) (.ask () fun _ => .fail)
theorem hidden_write :
    drive clear output erasing false = ([true],false) ∧ ¬ QuietAt clear erasing false := by
  constructor
  · rfl
  · intro quiet
    have := quiet true
    contradiction

end Examples


section Cost
open FirstWitness

/-- After a first hit, this is precisely the part that the short
traversal does not visit. An empty suffix need not mean a miss. -/
def skipped (w : World X) : List X → List X
  | [] => []
  | x :: xs => if w x then xs else skipped w xs

theorem partition (w : World X) (xs : List X) :
    log w xs ++ skipped w xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases found : w x <;> simp [log,skipped,found,ih]

theorem saved (w : World X) (xs : List X) (i : Nat)
    (win : Hit w xs 0 i) :
    (log w xs).length = i + 1 ∧ skipped w xs = win.after := by
  rcases win with ⟨before,x,after,rfl,rfl,earlier,yes⟩
  simp only [Nat.zero_add]
  induction before with
  | nil => simp [log,skipped,yes]
  | cons y ys ih =>
    have miss := earlier y List.mem_cons_self
    have tail := ih (fun z hz => earlier z (List.mem_cons_of_mem _ hz))
    simp [log,skipped,miss,tail]

def work (price : X → Nat) (xs : List X) := (xs.map price).sum

/-- Charge both routes for setup, and count repeated items separately.
The short route wins exactly when the skipped work pays for its
extra setup. A hit on the last row gives no such saving. -/
theorem cheaper_iff (w : World X) (xs : List X) (price : X → Nat)
    (earlySetup fullSetup : Nat) :
    earlySetup + work price (log w xs) < fullSetup + work price xs ↔
      earlySetup < fullSetup + work price (skipped w xs) := by
  have split : work price xs = work price (log w xs) + work price (skipped w xs) := by
    conv => lhs; rw [← partition w xs]
    simp [work]
  rw [split]
  omega

/-- The measured operation is the same one as in the trace and
first-witness theorems. Only the predicate calls are priced here. -/
theorem same_answer_exact_saving (w : World X) (xs : List X) :
    let marked := FilterWitness.logged w (fun x => [x])
    FilterWitness.short marked xs = [((answer w 0 xs).isSome, log w xs)] ∧
    FilterWitness.eager marked xs = [((answer w 0 xs).isSome, xs)] ∧
    (log w xs).length + (skipped w xs).length = xs.length := by
  dsimp only
  rw [FilterWitness.short_trace w _ 0, FilterWitness.eager_trace w _ 0]
  simpa using congrArg List.length (partition w xs)

/-- Each additional tail cell on an input whose head succeeds costs
the eager traversal one extra predicate call. -/
theorem first_saves_tail (w : World X) (x : X) (xs : List X) (hit : w x = true) :
    (log w (x :: xs)).length = 1 ∧
    (x :: xs).length - (log w (x :: xs)).length = xs.length ∧
    (∀ extra : Nat, extra + work (fun _ => 1) (log w (x :: xs)) <
      work (fun _ => 1) (x :: xs) ↔ extra < xs.length) := by
  have count : ∀ l : List X, work (fun _ => 1) l = l.length := by
    intro l
    simp [work]
  simp [count,log,hit]

end Cost


/-! ### Interrupting an ordered search

One transition opens a choice, drops an empty alternative, services a
request or passes a result to the consumer. Each such interaction is
atomic here. This measures the search protocol, not the cost inside a
host action. -/

structure Cursor (R : Q → Type) (A S B : Type) where
  todo : List (Program Q R A)
  world : S
  sent : List B

variable (k : A → Visit S B)

def step : Cursor R A S B → Cursor R A S B
  | ⟨[],s,ys⟩ => ⟨[],s,ys⟩
  | ⟨.ret a :: todo,s,ys⟩ =>
      let r := k a s
      ⟨todo,r.2,ys ++ r.1⟩
  | ⟨.fail :: todo,s,ys⟩ => ⟨todo,s,ys⟩
  | ⟨.choose p q :: todo,s,ys⟩ => ⟨p :: q :: todo,s,ys⟩
  | ⟨.ask q next :: todo,s,ys⟩ =>
      let r := h q s
      ⟨next r.1 :: todo,r.2,ys⟩

def resume (n : Nat) := (step h k)^[n]

theorem split (m n : Nat) (c : Cursor R A S B) :
    resume h k n (resume h k m c) = resume h k (m+n) c := by
  rw [Nat.add_comm m n]
  exact (Function.iterate_add_apply (step h k) n m c).symm

def drain : List (Program Q R A) → Visit S B
  | [] => fun s => ([],s)
  | p :: ps => thenVisit (drive h k p) (drain ps)

def complete (c : Cursor R A S B) : List B × S :=
  let r := drain h k c.todo c.world
  (c.sent ++ r.1,r.2)

theorem one_step (c : Cursor R A S B) :
    complete h k (step h k c) = complete h k c := by
  rcases c with ⟨_|⟨p,ps⟩,s,ys⟩
  · rfl
  cases p <;> simp [step,complete,drain,thenVisit,drive,List.append_assoc]

theorem interrupt (n : Nat) (c : Cursor R A S B) :
    complete h k (resume h k n c) = complete h k c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [resume, Function.iterate_succ_apply',one_step]
    exact ih

/-- A finite derivation can really run to the next sibling. For a
choice, the right branch starts in the world produced by the left,
with no duplication of its messages. -/
theorem reaches (p : Program Q R A) (todo : List (Program Q R A)) (s : S) (ys : List B) :
    ∃ n, resume h k n ⟨p :: todo,s,ys⟩ =
      ⟨todo,(drive h k p s).2,ys ++ (drive h k p s).1⟩ := by
  induction p generalizing todo s ys with
  | ret a => exact ⟨1,rfl⟩
  | fail => exact ⟨1,by simp [drive,resume,step]⟩
  | ask q f ih =>
    obtain ⟨n,done⟩ := ih (h q s).1 todo (h q s).2 ys
    exact ⟨n+1,done⟩
  | choose p q ip iq =>
    obtain ⟨m,left⟩ := ip (q :: todo) s ys
    obtain ⟨n,right⟩ := iq todo (drive h k p s).2 (ys ++ (drive h k p s).1)
    refine ⟨(m+n)+1,?_⟩
    change resume h k (m+n) ⟨p :: q :: todo,s,ys⟩ = _
    rw [← split,left,right]
    simp [drive,thenVisit,List.append_assoc]

/-- At a cut, keeping the prefix and replacing the host and consumer
only for the pending work is sound exactly when the remaining ordered
outputs and final worlds agree. Already sent values cancel, even if
the prefix contains duplicates. -/
theorem handoff_iff (other : Host R S) (next : A → Visit S B)
    (n : Nat) (c : Cursor R A S B) :
    let saved := resume h k n c
    complete other next saved = complete h k c ↔
      drain other next saved.todo saved.world = drain h k saved.todo saved.world := by
  have cancel (t : Cursor R A S B) :
      complete other next t = complete h k t ↔
      drain other next t.todo t.world = drain h k t.todo t.world := by
    unfold complete
    cases drain other next t.todo t.world
    cases drain h k t.todo t.world
    simp
  dsimp only
  rw [← cancel (resume h k n c), interrupt]

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.SharedFilter
