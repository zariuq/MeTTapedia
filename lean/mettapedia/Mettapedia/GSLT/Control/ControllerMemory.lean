module

public import Mettapedia.GSLT.Logic.TaskRelativeMemory
public import Mathlib.Data.Finset.Card

/-!
# Memory needed by a ranked controller

A winning policy with decreasing ranks has a finite horizon from every
live state. A history may reach the same future decisions in several
ways. Assign its code after the codes of all live successors. Compare
the command and the partial map from signals to continuation codes.

The observable result includes whether the controller can continue.
This fixes the treatment of signals outside the current domain. The
minimum concerns the given policy and this observation. A different
winning policy might need less memory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ControllerMemory

open Core.NonFactorization TaskRelativeMemory

universe u v w
variable {M : Type u} {I : Type v} {A : Type w}

/-- The whole response to one history. A signal outside the domain
has no successor command. -/
inductive Code (I : Type v) (A : Type w) where
  | stop
  | issue (command : A) (more : I → Code I A)

namespace Code

def read : Code I A → Option A
  | .stop => none
  | .issue a _ => some a

def advance : Code I A → I → Code I A
  | .stop, _ => .stop
  | .issue _ more, input => more input

/-- Each different code has a distinguishing finite sequence. -/
theorem ext_iff (x y : Code I A) :
    x = y ↔ ∀ word : List I, read (word.foldl advance x) = read (word.foldl advance y) := by
  refine ⟨by rintro rfl _; rfl,?_⟩
  induction x generalizing y with
  | stop =>
    intro h
    cases y with
    | stop => rfl
    | issue a next => exact absurd (h []) (by simp [read])
  | issue a more ih =>
    intro h
    cases y with
    | stop => exact absurd (h []) (by simp [read])
    | issue b next =>
      have same : a = b := Option.some.inj (h [])
      have later : more = next := funext fun i => ih i _ fun w => h (i::w)
      rw [same,later]

end Code

structure Machine (M : Type u) (I : Type v) (A : Type w) where
  command : M → A
  next : M → I → Option M
  rank : M → ℕ
  falls : ∀ x i y, next x i = some y → rank y < rank x

namespace Machine
variable (C : Machine M I A)

def step (s : Option M) (i : I) := s.bind fun x => C.next x i

def test (a : Option A) (s : Option M) := s.map C.command = a

def code : Option M → Code I A
  | none => .stop
  | some m => .issue (C.command m) fun i => code (C.next m i)
termination_by s => match s with | none => 0 | some x => C.rank x + 1
decreasing_by
  cases h : C.next m i with
  | none => simp
  | some y => exact Nat.succ_lt_succ (C.falls m i y h)

@[simp] theorem command_code (s : Option M) :
    (C.code s).read = s.map C.command := by
  cases s <;> simp [code,Code.read]

@[simp] theorem step_code (s : Option M) (i : I) :
    (C.code s).advance i = C.code (C.step s i) := by
  cases s <;> simp [code,Code.advance,step]

def implementation :
    Realization C.step (Result := fun _ => Prop) C.test C.code where
  update := Code.advance
  read := fun a c => c.read = a
  update_agrees := C.step_code
  read_agrees := by intro a s; simp [test]

theorem exact (s t : Option M) :
    C.code s = C.code t ↔
      profile C.step (Result := fun _ => Prop) C.test s = profile C.step C.test t := by
  rw [Code.ext_iff]
  have answers (w : List I) (x : Option M) :
      Code.read (w.foldl Code.advance (C.code x)) = (w.foldl C.step x).map C.command := by
    exact (congrArg Code.read (Realization.foldl_agrees C.step C.test C.implementation w x)).trans (C.command_code _)
  simp only [answers]
  constructor
  · intro h
    funext w a
    exact congrArg (· = a) (h w)
  · intro h w
    have e := congrFun (congrFun h w) ((w.foldl C.step t).map C.command)
    exact Eq.mpr e rfl

def remaining : Option M → ℕ
  | none => 0
  | some x => C.rank x + 1

theorem ended (s : Option M) (word : List I) (spent : C.remaining s ≤ word.length) :
    word.foldl C.step s = none := by
  induction word generalizing s with
  | nil => cases s <;> simp_all [remaining]
  | cons i w ih =>
    rw [List.foldl_cons]
    apply ih
    cases s with
    | none => exact Nat.zero_le _
    | some x =>
      simp only [remaining,List.length_cons,Nat.succ_le_succ_iff] at spent
      simp only [step,Option.bind_some]
      cases h : C.next x i with
      | none => exact Nat.zero_le _
      | some y => exact (C.falls x i y h).trans_le spent

/-- A finite continuation distinguishes any two codes. The bound
depends only on the two ranks and includes the possibility of refusal. -/
theorem short_test {s t : Option M} (different : C.code s ≠ C.code t) :
    ∃ word : List I, word.length < max (C.remaining s) (C.remaining t) ∧
      (word.foldl C.step s).map C.command ≠ (word.foldl C.step t).map C.command := by
  have mismatch : ¬ ∀ w : List I,
      (w.foldl C.step s).map C.command = (w.foldl C.step t).map C.command := by
    intro all
    apply different
    apply (C.exact _ _).mpr
    funext w a
    exact congrArg (· = a) (all w)
  push Not at mismatch
  obtain ⟨word,ne⟩ := mismatch
  refine ⟨word,lt_of_not_ge (fun late => ne ?_),ne⟩
  rw [C.ended s word (max_le_iff.mp late).1, C.ended t word (max_le_iff.mp late).2]

/-- Count only used live states. A controller allowed to keep new
auxiliary states still cannot beat this bound on the represented ones. -/
theorem minimum {B : Type*} [DecidableEq B] [DecidableEq (Code I A)]
    (keep : M → B) (run : Realization C.step (Result := fun _ => Prop) C.test (Option.map keep))
    (states : Finset M) :
    (states.image (fun m => C.code (some m))).card ≤ (states.image keep).card := by
  have invariant : ConstantOnFibers keep (fun m => C.code (some m)) := by
    intro x y same
    apply (C.exact _ _).mpr
    funext w a
    have h := (Realization.futureRealization C.step C.test run).agrees (w,a) (some x)
    have k := (Realization.futureRealization C.step C.test run).agrees (w,a) (some y)
    rw [show (some x).map keep = (some y).map keep by simp [same]] at h
    exact h.symm.trans k
  let _ : Nonempty (Code I A) := ⟨.stop⟩
  obtain ⟨decode,h⟩ := (factors_iff_constantOnFibers_of_nonempty _ _).mpr invariant
  have shared : (fun m => C.code (some m)) = decode ∘ keep := (funext h).symm
  rw [shared,← Finset.image_image]
  exact Finset.card_image_le

end Machine

namespace Example

inductive Place where
  | wait (side : Bool)
  | door (side : Bool)

open Place

/-- The sensor says when the courier has arrived at the door.
The two doors can use either a common command or opposite commands. -/
def courier (separate : Bool) : Machine Place Bool (Option Bool) where
  command
    | .wait _ => none
    | .door side => some (separate && side)
  next
    | .wait side, true => some (.door side)
    | _, _ => none
  rank
    | .wait _ => 1
    | .door _ => 0
  falls := by
    intro s i t h
    cases s <;> cases i <;> cases t <;> simp_all

theorem same_now (separate : Bool) :
    (courier separate).command (wait false) = (courier separate).command (wait true) := by
  rfl

theorem share_iff (separate : Bool) :
    (courier separate).code (some (wait false)) =
      (courier separate).code (some (wait true)) ↔ separate = false := by
  cases separate
  · have doors : (courier false).code (some (door false)) =
        (courier false).code (some (door true)) := by
      rw [Machine.code,Machine.code]
      rfl
    refine iff_of_true ?_ rfl
    rw [Machine.code,Machine.code]
    congr 1
    funext input
    cases input
    · rfl
    · exact doors
  · refine iff_of_false ?_ (by decide)
    intro same
    have future := congrArg (fun c : Code Bool (Option Bool) => (c.advance true).read) same
    simp [Machine.step_code,Machine.command_code,Machine.step,courier] at future

end Example

end Mettapedia.GSLT.Control.ControllerMemory
