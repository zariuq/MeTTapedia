module

public import Mettapedia.Languages.MeTTa.Relay.StudySupport
public import Mathlib.Data.Fintype.Basic

/-!
# Repairing a policy space after an experiment changes

The client can ask a question or offer a choice. Only alternatives
of a choice may be removed. In particular, different replies can
lead to different subplans, but a choice before any distinguishing
question must be safe for the entire current information set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.StudyRepair

open Handler Diagnosis Journal

variable {Q A : Type} {R : Q → Type}

inductive Trim : Program Q R A → Type where
  | ret (x : A) : Trim (.ret x)
  | fail : Trim .fail
  | both {p q} : Trim p → Trim q → Trim (.choose p q)
  | left {p q} : Trim p → Trim (.choose p q)
  | right {p q} : Trim q → Trim (.choose p q)
  | ask {q : Q} {k : R q → Program Q R A} :
      ((x : R q) → Trim (k x)) → Trim (.ask q k)

variable {p l r : Program Q R A}

def run : {p : Program Q R A} → Trim p → Program Q R A
  | _, .ret x => .ret x
  | _, .fail => .fail
  | _, .both a b => .choose (run a) (run b)
  | _, .left a => run a
  | _, .right b => run b
  | .ask q _, .ask f => .ask q fun x => run (f x)

/-- Containment is by original occurrence, not by equality of the
remaining programs. Deleting a duplicate is observable here. -/
def Below : {p : Program Q R A} → Trim p → Trim p → Prop
  | _, .ret _, .ret _ => True
  | _, .fail, .fail => True
  | _, .both a b, .both c d => Below a c ∧ Below b d
  | _, .left a, .left c | _, .left a, .both c _ => Below a c
  | _, .right b, .right d | _, .right b, .both _ d => Below b d
  | _, .ask f, .ask g => ∀ x, Below (f x) (g x)
  | _, _, _ => False

theorem antisymm {x y : Trim p} (a : Below x y) (b : Below y x) : x = y := by
  induction x with
  | ret | fail => cases y; rfl
  | left _ ih | right _ ih =>
    cases y <;> simp [Below] at a b ⊢
    exact ih a b
  | both _ _ ia ib =>
    cases y <;> simp [Below] at a b ⊢
    exact ⟨ia a.1 b.1,ib a.2 b.2⟩
  | ask f ih =>
    cases y with
    | ask g =>
      have : f = g := funext fun x => ih x (a x) (b x)
      rw [this]

abbrev Table (R : Q → Type) (A : Type) := List (World R × A)

def valid (rows : Table R A) (n : ℕ) (t : Trim p) : Prop :=
  ∀ row ∈ rows, Correct row.1 row.2 (run t) n

def Best (rows : Table R A) (n : ℕ) : Option (Trim p) → Prop
  | none => ∀ t : Trim p, ¬ valid rows n t
  | some t => valid rows n t ∧ ∀ u : Trim p, valid rows n u → Below u t

def merge : Option (Trim l) → Option (Trim r) → Option (Trim (.choose l r))
  | some a, some b => some (.both a b)
  | some a, none => some (.left a)
  | none, some b => some (.right b)
  | none, none => none

theorem valid_both {rows : Table R A} {n : ℕ} (a : Trim l) (b : Trim r) :
    valid rows n (.both a b) ↔ valid rows n a ∧ valid rows n b := by
  simp only [valid,run, ← identifies_iff,Identifies, nonempty_prod,forall_and]

theorem merge_best {x : Option (Trim l)} {y : Option (Trim r)}
    {rows : Table R A} {n : ℕ} (a : Best rows n x) (b : Best rows n y) :
    Best rows n (merge x y) := by
  cases x <;> cases y <;> simp only [merge,Best] at a b ⊢
  · intro t h
    cases t with
    | both _ _ => exact a _ (valid_both _ _ |>.mp h).1
    | left _ => exact a _ h
    | right _ => exact b _ h
  · refine ⟨b.1, ?_⟩
    intro t h
    cases t with
    | both _ _ => exact (a _ (valid_both _ _ |>.mp h).1).elim
    | left _ => exact (a _ h).elim
    | right _ => exact b.2 _ h
  · refine ⟨a.1, ?_⟩
    intro t h
    cases t with
    | both _ _ => exact (b _ (valid_both _ _ |>.mp h).2).elim
    | left _ => exact a.2 _ h
    | right _ => exact (b _ h).elim
  · refine ⟨(valid_both ..).mpr ⟨a.1,b.1⟩, ?_⟩
    intro t h
    cases t with
    | both _ _ =>
      obtain ⟨hl,hr⟩ := (valid_both ..).mp h
      exact ⟨a.2 _ hl,b.2 _ hr⟩
    | left _ => exact a.2 _ h
    | right _ => exact b.2 _ h

theorem correct_ask {q : Q} {k : R q → Program Q R A} {w : World R} {n : ℕ} {a : A} :
    Correct w a (.ask q k) n ↔
      0 < n ∧ ∃ x, w q = some x ∧ Correct w a (k x) (n-1) := by
  cases n with
  | zero => simp [← identifies_iff,Identifies]
  | succ n => cases h : w q <;> simp [← identifies_iff,Identifies,h]

variable [∀ q, DecidableEq (R q)]

def part (rows : Table R A) {q : Q} (x : R q) :=
  rows.filter (fun row => row.1 q == some x)

def canAsk (rows : Table R A) (q : Q) (n : ℕ) :=
  ∀ row ∈ rows, 0 < n ∧ (row.1 q).isSome = true

instance (rows : Table R A) (q : Q) (n : ℕ) : Decidable (canAsk rows q n) := by
  unfold canAsk
  infer_instance

theorem valid_ask {q : Q} {k : R q → Program Q R A} {rows : Table R A}
    {n : ℕ} (f : ∀ x, Trim (k x)) :
    valid rows n (.ask f) ↔ canAsk rows q n ∧ ∀ x, valid (part rows x) (n-1) (f x) := by
  simp only [valid,run,correct_ask,canAsk,part,List.mem_filter,beq_iff_eq]
  constructor
  · intro h
    constructor
    · intro row mem
      obtain ⟨le,x,eq,_⟩ := h row mem
      exact ⟨le,by rw [eq]; rfl⟩
    · rintro x row ⟨mem,eq⟩
      obtain ⟨_,y,test,ok⟩ := h row mem
      rw [Option.some.inj (eq.symm.trans test)]
      exact ok
  · rintro ⟨sound,proceed⟩ row mem
    obtain ⟨le,some⟩ := sound row mem
    obtain ⟨x,yes⟩ := Option.isSome_iff_exists.mp some
    exact ⟨le,x,yes,proceed x row ⟨mem,yes⟩⟩

variable [∀ q, Fintype (R q)]

def together {q : Q} {k : R q → Program Q R A} (branches : ∀ x, Option (Trim (k x))) :
    Option (Trim (.ask q k)) :=
  if ready : ∀ x, (branches x).isSome then
    some (.ask fun x => (branches x).get (ready x))
  else none

theorem best_ask {q : Q} {k : R q → Program Q R A} {rows : Table R A}
    {n : ℕ} (h : canAsk rows q n) (branches : ∀ x, Option (Trim (k x)))
    (ih : ∀ x, Best (part rows x) (n-1) (branches x)) :
    Best rows n (together branches) := by
  unfold together
  split
  · rename_i all
    have each (x : R q) :
        Best (part rows x) (n-1) (some ((branches x).get (all x))) := by
      rw [Option.some_get]
      exact ih x
    constructor
    · exact (valid_ask _).mpr ⟨h,fun x => (show _ ∧ _ from each x).1⟩
    · intro t ok
      cases t
      rename_i f
      exact fun x => (show _ ∧ _ from each x).2 _ (((valid_ask f).mp ok).2 x)
  · rename_i missing
    intro t ok
    cases t
    rename_i f
    apply missing
    intro x
    have eligible := ((valid_ask f).mp ok).2 x
    specialize ih x
    cases here : branches x with
    | some _ => rfl
    | none =>
      rw [here] at ih
      exact (ih (f x) eligible).elim

variable [DecidableEq A]

def prune : (p : Program Q R A) → Table R A → ℕ → Option (Trim p)
  | .ret a, rows, _ => if ∀ row ∈ rows, a = row.2 then some (.ret a) else none
  | .fail, rows, _ => if rows.isEmpty then some .fail else none
  | .choose p q, rows, n => merge (prune p rows n) (prune q rows n)
  | .ask q k, rows, n =>
      if canAsk rows q n then together (fun x => prune (k x) (part rows x) (n-1))
      else none

/-- No ordering or equality on the models is used. Every finite table
of partial dependent responses is admitted. Failure excludes every
repair by pruning; success gives the unique greatest surviving trim. -/
theorem prune_best (p : Program Q R A) (rows : Table R A) (n : ℕ) :
    Best rows n (prune p rows n) := by
  induction p generalizing rows n with
  | ret a =>
    have accepts : valid rows n (Trim.ret (R := R) a) ↔ ∀ row ∈ rows, a = row.2 := by
      simp [valid,run,Correct,paths,cost]
    rw [prune]
    split
    · rename_i h
      exact ⟨accepts.mpr h,fun t _ => by cases t; exact True.intro⟩
    · rename_i h
      intro t ok
      cases t
      exact h (accepts.mp ok)
  | fail =>
    rw [prune]
    cases rows with
    | nil =>
      simp only [List.isEmpty_nil,↓reduceIte,Best]
      exact ⟨by simp [valid],fun t _ => by cases t; exact True.intro⟩
    | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true,↓reduceIte,Best]
      intro t ok
      cases t
      have impossible := ok hd List.mem_cons_self
      simp [Correct,run,paths] at impossible
  | choose p q ip iq =>
    rw [prune]
    exact merge_best (ip rows n) (iq rows n)
  | ask q k ih =>
    rw [prune]
    split
    · rename_i h
      exact best_ask h _ (fun x => ih x _ _)
    · rename_i h
      intro t ok
      cases t
      exact h ((valid_ask _).mp ok).1

theorem exact_repair (t : Trim p) (rows : Table R A) (n : ℕ) :
    prune p rows n = some t ↔
      valid rows n t ∧ ∀ u : Trim p, valid rows n u → Below u t := by
  have best := prune_best p rows n
  cases h : prune p rows n with
  | none =>
    rw [h] at best
    exact ⟨by intro h; contradiction, fun a => (best _ a.1).elim⟩
  | some u =>
    rw [h,Best] at best
    exact ⟨fun eq => Option.some.inj eq ▸ best,
      fun a => congrArg some (antisymm (a.2 _ best.1) (best.2 _ a.1))⟩

theorem impossible_iff (p : Program Q R A) (rows : Table R A) (n : ℕ) :
    prune p rows n = none ↔ ∀ t : Trim p, ¬ valid rows n t := by
  have best := prune_best p rows n
  cases h : prune p rows n <;> rw [h, Best] at best
  · exact iff_of_true rfl best
  · exact ⟨by intro h; contradiction, fun no => (no _ best.1).elim⟩

section Projection

omit [∀ q, DecidableEq (R q)] [∀ q, Fintype (R q)] [DecidableEq A]

/-- Project the tuple of reasons along the original choice occurrences.
A request consumes one unit of the same budget as before. -/
def project (w : World R) (a : A) : {p : Program Q R A} → (t : Trim p) →
    (n : ℕ) → Identifies w a p n → Identifies w a (run t) n
  | _, .ret _, _, h => h
  | _, .fail, _, h => h
  | _, .left l, n, h => project w a l n h.1
  | _, .right r, n, h => project w a r n h.2
  | _, .both l r, n, h => (project w a l n h.1, project w a r n h.2)
  | _, .ask _, 0, h => Empty.elim h
  | .ask q k, .ask f, n+1, h => by
    rw [Identifies] at h
    rw [run,Identifies]
    cases hw : w q with
    | none => rw [hw] at h; exact Empty.elim h
    | some x => rw [hw] at h; exact project w a (f x) n h

/-- After pruning it is the retained reads, not all original reads,
that have to be stable for this particular projection. -/
def salvage {w v : World R} {n : ℕ} {a : A} (t : Trim p)
    (same : StudySupport.Agrees (run t) w v) (original : Identifies w a p n) :
    Identifies v a (run t) n :=
  cast (StudySupport.transport same a n) (project w a t n original)

private theorem bind_mono {U V : Type} {f g : U → Multiset V}
    (h : ∀ i, f i ≤ g i) (xs : Multiset U) : xs.bind f ≤ xs.bind g := by
  induction xs using Multiset.induction_on with
  | empty => simp
  | cons i xs ih =>
    rw [Multiset.cons_bind,Multiset.cons_bind]
    exact add_le_add (h i) ih

/-- Submultiset, not just inclusion of possible answers. Valid even
for a nondeterministic server outside the design catalogue. It does
not assert equality of bags, or sameness of a recorded choice path. -/
theorem no_invention (s : Server R) (t : Trim p) : observe s (run t) ≤ observe s p := by
  induction t with
  | ret | fail => exact le_rfl
  | left _ ih => exact ih.trans (Multiset.le_add_right _ _)
  | right _ ih => exact ih.trans (Multiset.le_add_left _ _)
  | both _ _ ia ib => exact add_le_add ia ib
  | ask f ih =>
    rw [run,observe,observe]
    apply bind_mono
    intro x
    cases x with
    | ok y => exact ih y
    | bad | waiting => exact le_rfl

end Projection

namespace Controls

open Forecast.Controls

def menu : Program Bool Bits ℕ := .choose (.ret 0) (.ret 1)
def rows : Table Bits ℕ := [(dark,0),(bright,1)]

theorem no_hidden_information : prune menu rows 0 = none := by decide

def askFirst : Program Bool Bits ℕ := .ask false (fun _ => menu)
def retained : Trim askFirst :=
  .ask (fun b => if b then .right (.ret 1) else .left (.ret 0))

theorem conditional : prune askFirst rows 1 = some retained := by
  simp [askFirst,menu,prune,canAsk,rows,part,dark,bright,merge,together,retained]
  funext b
  cases b <;> rfl

/-- Losing a branch can preserve identification without preserving
how many times the same result is offered. -/
theorem multiplicity :
    let two : Program Bool Bits ℕ := .choose (.ret 0) (.ret 0)
    let one : Trim two := .left (.ret 0)
    Correct dark 0 two 0 ∧ Correct dark 0 (run one) 0 ∧
    (observe (predicted dark) two).card = 2 ∧
    (observe (predicted dark) (run one)).card = 1 := by
  refine ⟨(identifies_iff ..).mp ⟨⟨⟨rfl⟩,⟨rfl⟩⟩⟩, (identifies_iff ..).mp ⟨⟨rfl⟩⟩, ?_, ?_⟩ <;>
    simp [observe,run]

def second : Program Bool Bits ℕ :=
  .ask true (fun b => if b then .ret 1 else .ret 0)
def offered : Program Bool Bits ℕ := .choose guess second
def keepFirst : Trim offered := .left (.ask (fun _ => .ret 0))
def changed : World Bits := fun q => some q

theorem salvaged :
    Nonempty (Identifies dark 0 offered 1) ∧
    ¬ Correct changed 0 offered 1 ∧
    Nonempty (Identifies changed 0 (run keepFirst) 1) := by
  have old : Identifies dark 0 offered 1 := ⟨⟨rfl⟩,⟨rfl⟩⟩
  have agreement : StudySupport.Agrees (run keepFirst) dark changed := by
    intro q h
    simp [keepFirst,run,StudySupport.reads,dark] at h
    subst q
    rfl
  refine ⟨⟨old⟩, ?_, ⟨salvage keepFirst agreement old⟩⟩
  rw [← identifies_iff]
  rintro ⟨h⟩
  exact Nat.one_ne_zero h.2.down

/-- A proof of the residual judgement does not identify which
occurrence was retained. The two trims are incomparable. -/
theorem origins :
    let two : Program Bool Bits ℕ := .choose (.ret 0) (.ret 0)
    let l : Trim two := .left (.ret 0)
    let r : Trim two := .right (.ret 0)
    run l = run r ∧ ¬ Below l r ∧ ¬ Below r l ∧
      (Identifies dark 0 two 0 → Nonempty (Identifies dark 0 (run l) 0) ∧
        Nonempty (Identifies dark 0 (run r) 0)) := by
  dsimp only
  exact ⟨rfl, not_false, not_false, fun e =>
    ⟨⟨project dark 0 (.left (.ret 0)) 0 e⟩,⟨project dark 0 (.right (.ret 0)) 0 e⟩⟩⟩

end Controls

end Mettapedia.Languages.MeTTa.Relay.StudyRepair
