module

public import Mettapedia.GSLT.Parsing.ScopedGrammarJournal
public import Mettapedia.GSLT.Parsing.ScopedGrammarLevels

/-!
# Scoped operator declarations

An entry has one phase and a whole ordered bucket of alternatives.
Overriding one token leaves the other phase alone. A priority belongs
to the category, independently of the spelling currently visible.
The reference tables retain four membership predicates. The updater
uses a reference count for each class at each priority. The newest
active bucket wins independently on each side.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ScopedGrammar

open KeyedParserDispatch (Phase Key)

inductive Form
  | binder
  | operator (fixity : Fixity) (priority : Nat)
  deriving DecidableEq, Repr

def Form.phase : Form → Phase
  | .binder => .leading
  | .operator op _ => op.phase

structure Bucket (P : Type) where
  form : Form
  alternatives : List P
  deriving DecidableEq, Repr

structure Declaration (N P : Type) where
  category : N
  name : N
  aliases : List N
  bucket : Bucket P
  deriving DecidableEq, Repr

abbrev LevelKey (N : Type) := N × Nat

structure Tables (N P R : Type) where
  entries : Key N → Option (Bucket P)
  levels : LevelKey N → R

abbrev Counts := Class → Nat
abbrev Live (N P : Type) := Tables N P Counts

inductive Clash
  | leading | trailing | right | nonright
  deriving DecidableEq, Repr

/-- Diagnostic precedence follows the declaration form. Prefixes
first test for a trailing occupant. Trailing operators first test
for a prefix, then for an incompatible trailing associativity. -/
structure Flags where
  leading : Bool := false
  noLeading : Bool := false
  right : Bool := false
  noRight : Bool := false
  deriving DecidableEq, Repr

abbrev Source (N P : Type) := Tables N P Flags

def Flags.add (f : Flags) : Class → Flags
  | .leading => {f with leading := true, noRight := true}
  | .right => {f with noLeading := true, right := true}
  | .nonright => {f with noLeading := true, noRight := true}

def Flags.check (f : Flags) : Class → Option Clash
  | .leading => if f.noLeading then some .trailing else none
  | .right =>
      if f.leading then some .leading else if f.noRight then some .nonright else none
  | .nonright =>
      if f.leading then some .leading else if f.right then some .right else none

def flags (n : Counts) : Flags :=
  ⟨decide (0 < n .leading),decide (0 < n .right + n .nonright),
    decide (0 < n .right),decide (0 < n .leading + n .nonright)⟩

def conflict (wanted : Class) (n : Counts) : Option Clash :=
  match wanted with
  | .leading =>
    if n .right = 0 ∧ n .nonright = 0 then none else some .trailing
  | .right =>
    if n .leading ≠ 0 then some .leading
    else if n .nonright ≠ 0 then some .nonright else none
  | .nonright =>
    if n .leading ≠ 0 then some .leading
    else if n .right ≠ 0 then some .right else none

theorem conflict_exact (wanted : Class) (n : Counts) :
    conflict wanted n = (flags n).check wanted := by
  cases wanted <;> simp only [conflict,Flags.check,flags,decide_eq_true_eq] <;>
    split_ifs <;> first | rfl | omega

def Compatible (c : Class) (n : Counts) := ∀ other, other ≠ c → n other = 0

theorem compatible {c : Class} {n : Counts} :
    conflict c n = none ↔ Compatible c n := by
  unfold Compatible
  cases c <;> constructor
  all_goals first
    | intro h other different
      cases other <;> first | contradiction | unfold conflict at h; split_ifs at h <;> grind
    | intro h
      have lead := h .leading
      have right := h .right
      have nonright := h .nonright
      unfold conflict
      split_ifs <;> grind

def increase (n : Counts) (c : Class) (x : Class) :=
  if x = c then n x + 1 else n x

theorem recorded (c : Class) (n : Counts) : flags (increase n c) = (flags n).add c := by
  cases c <;> simp [flags,increase,Flags.add]

inductive Fault (N : Type)
  | outOfRange (priority : Nat)
  | reserved (priority : Nat)
  | occupied (priority : Nat) (byClass : Clash)
  | binderName (name : N)
  | prefixName (name : N)
  | noSection (actual : N)
  | wrongEnd (expected actual : N)
  deriving DecidableEq, Repr

variable {N P R : Type}

def empty : Live N P := ⟨fun _ => none,fun _ _ => 0⟩

def expand (t : Live N P) : Source N P := ⟨t.entries,fun i => flags (t.levels i)⟩

def Declaration.names (d : Declaration N P) := d.name :: d.aliases

def Declaration.key (d : Declaration N P) (x : N) : Key N :=
  ⟨d.category,d.bucket.form.phase,some x⟩

def Declaration.keys (d : Declaration N P) := d.names.map d.key

def Declaration.claim (d : Declaration N P) : Option (LevelKey N × Class) :=
  match d.bucket.form with
  | .binder => none
  | .operator kind p => some ((d.category,p),kind.owner)

/-- All alternatives associated with a spelling travel together. -/
def dispatch (t : Tables N P R) : KeyedParserDispatch.Store N P :=
  fun k => (t.entries k).map Bucket.alternatives

def incompatible (incoming : Form) (previous : Option (Bucket P)) : Bool :=
  match incoming,previous with
  | .binder,some ⟨.operator .pre _,_⟩ | .operator .pre _,some ⟨.binder,_⟩ => true
  | _,_ => false

def nameError (t : Tables N P R) (d : Declaration N P) : Option (Fault N) :=
  (d.names.find? (fun n => incompatible d.bucket.form (t.entries (d.key n)))).map
    (fun n => if d.bucket.form = .binder then .prefixName n else .binderName n)

theorem nameError_none {t : Tables N P R} {d : Declaration N P} :
    nameError t d = none ↔
      ∀ n ∈ d.names, incompatible d.bucket.form (t.entries (d.key n)) = false := by
  simp [nameError,List.find?_eq_none]

/-- Four independent membership tests serve as a specification.
Names are inspected only after the priority has passed. -/
def sourceError (g : Limits) (t : Source N P) (d : Declaration N P) : Option (Fault N) :=
  match d.claim with
  | none => nameError t d
  | some (slot,c) =>
    if slot.2 = 0 ∨ g.bound ≤ slot.2 then some (.outOfRange slot.2)
    else if g.nonrightOnly slot.2 ∧ c ≠ .nonright then some (.reserved slot.2)
    else match (t.levels slot).check c with
    | some reason => some (.occupied slot.2 reason)
    | none => nameError t d

def error (g : Limits) (t : Live N P) (d : Declaration N P) : Option (Fault N) :=
  match d.claim with
  | none => nameError t d
  | some (slot,c) =>
    if g.allows c slot.2 then
      match conflict c (t.levels slot) with
      | some reason => some (.occupied slot.2 reason)
      | none => nameError t d
    else if 0 < slot.2 ∧ slot.2 < g.bound then some (.reserved slot.2)
    else some (.outOfRange slot.2)

variable {g : Limits} {t : Live N P} {d : Declaration N P}

theorem error_exact (g : Limits) (t : Live N P) (d : Declaration N P) :
    error g t d = sourceError g (expand t) d := by
  unfold error sourceError
  cases d.claim with
  | none => rfl
  | some claim =>
    obtain ⟨slot,c⟩ := claim
    simp only [expand,conflict_exact,nameError,Limits.allows_iff]
    split_ifs <;> first | rfl | omega | grind

theorem admitted_iff :
    error g t d = none ↔
      (∀ slot c, d.claim = some (slot,c) →
        g.allows c slot.2 ∧ Compatible c (t.levels slot)) ∧
      ∀ n ∈ d.names, incompatible d.bucket.form (t.entries (d.key n)) = false := by
  rw [← nameError_none]
  unfold error
  cases d.claim with
  | none => simp
  | some claim =>
    obtain ⟨slot,c⟩ := claim
    by_cases valid : g.allows c slot.2
    · cases test : conflict c (t.levels slot) <;>
        simp [valid,← compatible,test]
    · simp [valid]
      split <;> nofun

end Mettapedia.GSLT.Parsing.ScopedGrammar
