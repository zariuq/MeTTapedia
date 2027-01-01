module

public import Mettapedia.Machines.TIsa.CheckedRealizations
public import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# Realization of placed operations as paths of machine instructions

The objects visible to a word program carry a representation on the
target. A generator comes with code that reaches the next representation
on every admitted input. Only compatible boundaries compose.

The target category records a machine state and the actual number of
instructions executed. Counts may depend on the input. The source path
category retains the chosen placement of each primitive. A separate
observation theorem permits replacing a whole path by a fused one with
different counts and different private state.

This is the free path construction on supported operations. It makes no
admission claim about arbitrary programs or hardware instructions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Realization

open CheckedRealizations (Target)
open _root_.CategoryTheory

/-- Not every indexed partial function is the execution of a machine. -/
class Runs (T : Target) : Prop where
  zero : ∀ s, T.steps 0 s = some s
  then_steps : ∀ {i j : ℕ} {a b c}, T.steps i a = some b →
    T.steps j b = some c → T.steps (i+j) a = some c

variable {T : Target}

/-- The domain of states at a placed boundary. -/
structure Site (T : Target) where
  accepts : T.Machine → Prop

abbrev Site.Input (p : Site T) := { s : T.Machine // p.accepts s }

structure Segment (p q : Site T) where
  cost : p.Input → ℕ
  arrive : p.Input → q.Input
  executes : ∀ s, T.steps (cost s) s.val = some (arrive s).val

namespace Segment

variable {p q r : Site T}

@[ext] theorem ext {x y : Segment p q} (cost : ∀ s, x.cost s = y.cost s)
    (endpoints : ∀ s, (x.arrive s).val = (y.arrive s).val) : x = y := by
  cases x
  cases y
  congr
  · exact funext cost
  · exact funext fun s => Subtype.ext (endpoints s)

variable [Runs T]

def empty (p : Site T) : Segment p p where
  cost _ := 0
  arrive := id
  executes s := Runs.zero (T := T) s.val

def thenDo (x : Segment p q) (y : Segment q r) : Segment p r where
  cost s := x.cost s + y.cost (x.arrive s)
  arrive s := y.arrive (x.arrive s)
  executes s := Runs.then_steps (T := T) (x.executes s) (y.executes _)

instance category (T : Target) [Runs T] : Category (Site T) where
  Hom := Segment
  id := empty
  comp := thenDo
  id_comp f := by apply Segment.ext <;> intro s <;> simp [thenDo,empty]
  comp_id f := by apply Segment.ext <;> intro s <;> simp [thenDo,empty]
  assoc f g h := by apply Segment.ext <;> intro s <;> simp [thenDo,Nat.add_assoc]

end Segment

/-- A boundary states which concrete inputs support each visible value.
A state cannot represent conflicting observations at the same boundary. -/
structure Port (T : Target) where
  Value : Type
  shows : T.Machine → Value → Prop
  unique : ∀ {s x y}, shows s x → shows s y → x = y
  inhabited : ∃ s x, shows s x

def Port.site (p : Port T) : Site T := ⟨fun s => ∃ v, p.shows s v⟩

noncomputable def Port.read (p : Port T) (s : p.site.Input) : p.Value := Classical.choose s.property

theorem Port.read_spec (p : Port T) (s : p.site.Input) : p.shows s.val (p.read s) :=
  Classical.choose_spec s.property

/-- The arithmetic or control action and a realization at this placement. -/
structure Operation (p q : Port T) where
  action : p.Value → q.Value
  machine : Segment p.site q.site
  sound : ∀ s x, p.shows s.val x → q.shows (machine.arrive s).val (action x)

instance operations (T : Target) : Quiver (Port T) := ⟨Operation⟩

variable [Runs T]

def placement (T : Target) [Runs T] : Port T ⥤q Site T where
  obj p := p.site
  map op := op.machine

/-- A path is lowered by composing its selected machine segments. -/
def lower (T : Target) [Runs T] : Paths (Port T) ⥤ Site T := Paths.lift (placement T)

variable {p q r : Port T}

def word {p q : Port T} : Quiver.Path p q → p.Value → q.Value
  | .nil => id
  | .cons rest last => last.action ∘ word rest

abbrev machine (path : Quiver.Path p q) : Segment p.site q.site :=
  (lower T).map (X := (Paths.of (Port T)).obj p) (Y := (Paths.of (Port T)).obj q) path

theorem identity (s : p.site.Input) :
    (machine (.nil : Quiver.Path p p)).cost s = 0 ∧
    (machine (.nil : Quiver.Path p p)).arrive s = s := ⟨rfl,rfl⟩

theorem composition (first : Quiver.Path p q) (second : Quiver.Path q r) :
    machine (first.comp second) = (machine first).thenDo (machine second) :=
  (lower T).map_comp (X := (Paths.of (Port T)).obj p) (Y := (Paths.of (Port T)).obj q)
    (Z := (Paths.of (Port T)).obj r) first second

theorem related (path : Quiver.Path p q) (s : p.site.Input) (x : p.Value) (h : p.shows s.val x) :
    q.shows ((machine path).arrive s).val (word path x) := by
  induction path with
  | nil => exact h
  | cons prev op ih =>
    exact op.sound ((machine prev).arrive s) (word prev x) ih

/-- Reading after the machine path is the same as applying the word
operations to the input observation. Successful execution is part of
the result, including the sum of the actual instruction counts. -/
theorem commutes (path : Quiver.Path p q) (s : p.site.Input) :
    T.steps ((machine path).cost s) s.val = some ((machine path).arrive s).val ∧
    q.read ((machine path).arrive s) = word path (p.read s) :=
  ⟨(machine path).executes s,q.unique (q.read_spec _) (related path s _ (p.read_spec s))⟩

/-- Equality of word actions licenses fusion even if the two native paths
are different. The reverse implication holds for all represented inputs. -/
theorem observed_iff (first second : Quiver.Path p q) :
    (∀ s : p.site.Input, q.read ((machine first).arrive s) =
      q.read ((machine second).arrive s)) ↔
    ∀ x, (∃ state, p.shows state x) → word first x = word second x := by
  constructor
  · rintro same x ⟨s,h⟩
    let a : p.site.Input := ⟨s,x,h⟩
    have eq := same a
    rw [(commutes first a).2,(commutes second a).2] at eq
    have r : p.read a = x := p.unique (p.read_spec a) h
    rwa [r] at eq
  · intro same s
    rw [(commutes first s).2,(commutes second s).2]
    exact same _ ⟨_,p.read_spec s⟩

end Mettapedia.Machines.TIsa.Realization
