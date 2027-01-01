module

public import Mettapedia.GSLT.Parsing.ScopedGrammarTranslation

/-!
# Recording the opening of a grammar scope

An imported namespace can stand for many productions. Store its name
once at activation, interleaved with single rules of the current file.
The reference semantics installs each rule immediately. The result below
applies to any table update, including updates whose order matters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ScopedGrammarOpenings

open ScopedGrammarState

variable {N R V : Type}

abbrev Library (N R : Type) := N → Option (List R)

inductive Mark (N R : Type) where
  | opened (ns : N)
  | one (rule : R)
  deriving DecidableEq, Repr

abbrev Log (N R : Type) := State N (Mark N R) (List (Mark N R))

def record (xs : List (Mark N R)) (x : Mark N R) := x :: xs

/-- An empty but registered scope can still establish a local boundary. -/
def start (lib : Library N R) : Log N R :=
  { initial [] with registry := fun ns => (lib ns).map fun _ => [.opened ns] }

def expand (lib : Library N R) : Mark N R → List R
  | .opened ns => (lib ns).getD []
  | .one r => [r]

def batch (add : V → R → V) (x : V) (rs : List R) := rs.foldl add x

def read (lib : Library N R) (add : V → R → V) (base : V) (xs : List (Mark N R)) :=
  xs.reverse.foldl (fun x m => batch add x (expand lib m)) base

theorem read_record (lib : Library N R) (add : V → R → V) (base : V)
    (xs : List (Mark N R)) (x : Mark N R) :
    read lib add base (record xs x) = batch add (read lib add base xs) (expand lib x) := by
  simp [read, record, List.foldl_append]

def unpack : Entry N (List R) → List (Entry N R)
  | .global rules => rules.map .global
  | .scoped name rules => rules.map (.scoped name)

def flatten (s : State N (List R) V) : State N R V where
  frames := s.frames
  registry := fun n => (s.registry n).map List.flatten
  published := s.published.flatMap unpack

def view (lib : Library N R) (add : V → R → V) (base : V) (s : Log N R) :=
  flatten (ScopedGrammarTranslation.state (read lib add base) (expand lib) s)

theorem at_start (lib : Library N R) (add : V → R → V) (base : V) :
    view lib add base (start lib) = { initial base with registry := lib } := by
  unfold view start ScopedGrammarTranslation.state flatten
  congr 1
  funext ns
  cases h : lib ns <;> simp [expand, h]

variable [DecidableEq N]

theorem flatten_activation (add : V → R → V) (reset : Bool) (n : N)
    (s : State N (List R) V) :
    flatten (activate reset (batch add) n s) = activate reset add n (flatten s) := by
  cases fs : s.frames with
  | nil => simp [activate, fs, flatten]
  | cons top more =>
    cases enabled : active n top <;> cases reg : s.registry n <;>
      simp [activate, flatten, fs, enabled, reg, List.foldl_flatten]
    rfl

theorem flatten_single (add : V → R → V) (e : Entry N R) (s : State N (List R) V) :
    flatten (register (batch add) (ScopedGrammarTranslation.entry (fun r => [r]) e) s) =
      register add e (flatten s) := by
  cases e with
  | global r =>
    simp [flatten, register, ScopedGrammarTranslation.entry, unpack, Frames.globalUpdate, batch]
  | «scoped» n r =>
    simp only [flatten, register, ScopedGrammarTranslation.entry, List.flatMap_append]
    congr 1
    · funext i
      cases s.registry n <;> by_cases hi : i = n <;> simp [hi]

omit [DecidableEq N] in
theorem singleton_frames (add : V → R → V) (r : R) (fs : List (Frame (List N) V)) :
    Frames.localUpdate (batch add) [r] fs = Frames.localUpdate add r fs := by
  induction fs with
  | nil => rfl
  | cons top more ih =>
    cases h : top.delimitsLocal <;> simp [Frames.localUpdate, h, ih, batch]

inductive Action (N R : Type) where
  | push
  | pop
  | delimit (count : Nat)
  | locally (r : R)
  | publish (e : Entry N R)
  | openScope (reset : Bool) (n : N)

def applyAction {A B : Type} (add : A → B → A) (convert : R → B)
    (s : State N B A) : Action N R → State N B A
  | .push => push s
  | .pop => pop s
  | .delimit k => delimit k s
  | .locally r => localEntry add (convert r) s
  | .publish e => register add (ScopedGrammarTranslation.entry convert e) s
  | .openScope reset n => activate reset add n s

theorem step (lib : Library N R) (add : V → R → V) (base : V)
    (s : Log N R) (a : Action N R) :
    view lib add base (applyAction record Mark.one s a) =
      applyAction add id (view lib add base s) a := by
  let f := read lib add base
  let m := expand lib
  have one := read_record lib add base
  unfold view
  cases a with
  | push =>
    rw [applyAction, ScopedGrammarTranslation.push, applyAction]
    rfl
  | pop =>
    rw [applyAction, ScopedGrammarTranslation.pop, applyAction]
    rfl
  | delimit k =>
    rw [applyAction, ScopedGrammarTranslation.delimit, applyAction]
    rfl
  | openScope b n =>
    rw [applyAction, ScopedGrammarTranslation.activate f m record (batch add) one,
      flatten_activation, applyAction]
  | locally r =>
    rw [applyAction, ScopedGrammarTranslation.localEntry f m record (batch add) one, applyAction]
    simp only [flatten, localEntry, f, m, expand, id_eq, singleton_frames]
  | publish e =>
    rw [applyAction, ScopedGrammarTranslation.register f m record (batch add) one, applyAction]
    have packed := flatten_single add e (ScopedGrammarTranslation.state f m s)
    cases e <;> exact packed

theorem history (lib : Library N R) (add : V → R → V) (base : V)
    (xs : List (Action N R)) (s : Log N R) :
    view lib add base (xs.foldl (applyAction record Mark.one) s) =
      xs.foldl (applyAction add id) (view lib add base s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons, List.foldl_cons, ih, step]

theorem run (lib : Library N R) (add : V → R → V) (base : V)
    (xs : List (Action N R)) :
    view lib add base (xs.foldl (applyAction record Mark.one) (start lib)) =
      xs.foldl (applyAction add id) { initial base with registry := lib } := by
  rw [history, at_start]

end Mettapedia.GSLT.Parsing.ScopedGrammarOpenings
