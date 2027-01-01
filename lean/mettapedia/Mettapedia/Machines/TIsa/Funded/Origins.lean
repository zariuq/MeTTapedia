module

public import Mettapedia.Machines.TIsa.Funded.Operations
public import Mettapedia.Machines.TIsa.ProgramCapture

/-!
# Source occurrences after instruction selection

A position includes the tail permission inherited at that occurrence.
For example, the same branch can occur in a loop and its pause handler.
Only the occurrence in tail position in the body can carry a back edge.
Paths survive moving an exit after the loop and duplicating a body.

A span names the source of the action being emitted. It does not list
all earlier values used by that action. A pure expression can have no
span, for example when it is folded into a later address calculation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Origins

open SourceSyntax Regions Extended ProgramCapture

variable {E : Type}

structure Focus (E : Type) where
  code : Form E
  tail : Bool

namespace Focus

/-- Child numbers are those of the source tree. The condition field of
a branch is a register, so the two statement children start at one. -/
def child (p : Focus E) (i : ℕ) : Option (Focus E) :=
  match p.code, i with
  | .seq x _, 0 => some ⟨x,false⟩
  | .seq _ y, 1 => some ⟨y,p.tail⟩
  | .branch _ x _, 1 | .branch _ _ x, 2 => some ⟨x,p.tail⟩
  | .counted _ _ _ x, 0 | .early _ _ _ _ x, 0 => some ⟨x,false⟩
  | .instruction (.transform (.funded _ x _)), 0 => some ⟨x,true⟩
  | .instruction (.transform (.funded _ _ y)), 1 => some ⟨y,false⟩
  | _, _ => none

def follow (p : Focus E) : List ℕ → Option (Focus E)
  | [] => some p
  | i :: is => (p.child i).bind fun q => q.follow is

theorem append (p : Focus E) (xs ys : List ℕ) :
    p.follow (xs ++ ys) = (p.follow xs).bind (fun q => q.follow ys) := by
  induction xs generalizing p with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.cons_append,follow]
    cases p.child i with
    | none => rfl
    | some q => exact ih q

theorem graft {p q : Focus E} {xs : List ℕ} (here : p.follow xs = some q) (ys : List ℕ) :
    p.follow (xs ++ ys) = q.follow ys := by rw [append,here]; rfl

theorem one (p : Focus E) (i : ℕ) (xs : List ℕ) :
    (p.child i).bind (fun q => atPath q.code xs) = atPath p.code (i :: xs) := by
  obtain ⟨s,t⟩ := p
  rcases i with _|_|_|i <;> cases s with
    | instruction op =>
      cases op with
      | transform f => cases f <;> rfl
      | _ => rfl
    | _ => rfl

theorem forget (p : Focus E) (xs : List ℕ) :
    (p.follow xs).map Focus.code = atPath p.code xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons i xs ih =>
    rw [follow,← one p]
    cases p.child i with
    | none => rfl
    | some q => exact ih q

def Scoped (p : Focus E) := wellScoped p.tail p.code = true

theorem child_scoped {p q : Focus E} {i : ℕ} (ok : p.Scoped) (next : p.child i = some q) :
    q.Scoped := by
  obtain ⟨s,t⟩ := p
  simp only [child] at next
  split at next <;> cases next
  all_goals
    simp only [Scoped,wellScoped,Bool.and_eq_true] at ok ⊢
    first | exact ok.1 | exact ok.2 | exact ok

theorem path_scoped {p q : Focus E} {xs : List ℕ} (ok : p.Scoped) (hit : p.follow xs = some q) :
    q.Scoped := by
  induction xs generalizing p with
  | nil => rw [follow] at hit; cases hit; exact ok
  | cons i xs ih =>
    rw [follow,Option.bind_eq_some_iff] at hit
    obtain ⟨r,h,next⟩ := hit
    exact ih (child_scoped ok h) next

end Focus

abbrev Site := Focus WordOperation

def stores : List String := ["STORE","STORE-TEST","STORE-DIRECT"]

def binary (constant : Bool) : List String :=
  if constant then ["BIN-IMM"] else ["BIN","BIN-IMM"]

def signed (cmd : SignedArithmetic.Command) : List String :=
  match cmd.op with
  | .multiply => binary (match cmd.right with | .immediate _ => true | _ => false)
  | .quotient _ | .remainder _ => ["BIN-DIVIDE"]

/-- These names classify the action at the current source location.
An IF may carry a loop latch only at a back edge. A register operand
can become a constant after propagation. -/
def names (p : Site) : List String :=
  match p.code with
  | .instruction i => match i.view with
    | .inl (.immediate ..) => ["IMM","IMM-FOLDED"]
    | .inl (.compare ..) => ["CMP","CMP-FLAGS","TEST","TEST-FLAGS"]
    | .inl (.address ..) => ["ADDR","ADDR-INDEX","ADDR-TEST","ADDR-DIRECT","ADDR-ELEMENT-CHECK"]
    | .inl (.load ..) => ["LOAD","LOAD-TEST","LOAD-DIRECT","LOAD-ELEMENT"]
    | .inl (.store ..) => stores
    | .inl (.binary ..) => binary false
    | .inl (.checked ..) => "BIN-CHECKED-IMM" :: binary false
    | .inl code => [instructionTemplate code]
    | .inr (.literal ..) => binary true
    | .inr (.target (.inl cmd)) => signed cmd
    | .inr (.target (.inr _)) => stores
    | .inr (.funded ..) => ["FUNDED-LOOP-ENTRY","FUNDED-LOOP-TOP","FUNDED-LOOP-LATCH","FUNDED-BYTE-PREFIX"]
    | .inr .leave => if p.tail then ["LEAVE"] else []
  | .ret .. => ["RETURN"]
  | .fund .. => ["FUND","FUND-H"]
  | .branch .. => ["IF","IF-ELSE","IF-END","IF-EXIT","IF-FLAGS","IF-FLAGS-EXIT"] ++
      (if p.tail then ["FUNDED-LOOP-LATCH"] else [])
  | .counted .. => ["LOOP-ENTRY","HOIST-TEST","LOOP-LINE","FAST-EXIT","FAST-LATCH","LOOP-LATCH"]
  | .early .. => ["EARLY-LOOP-ENTRY","HOIST-TEST","LOOP-LINE","FAST-EXIT","EARLY-FAST-LATCH","EARLY-LOOP-LATCH"]
  | .seq .. | .skip => []

def wrapper : List String := ["PROLOGUE","FAILURE","EPILOGUE"]

def source (p : Site) (s : Span) : Bool :=
  match s.path with
  | none => wrapper.contains s.kind
  | some path => (p.follow path).any fun q => (names q).contains s.kind

/-- A successful lookup determines the occurrence even if the same
piece of syntax appears elsewhere with a different context. -/
theorem source_iff {p : Site} {s : Span} {path : List ℕ}
    (loc : s.path = some path) :
    source p s = true ↔ ∃ q, p.follow path = some q ∧ s.kind ∈ names q := by
  simp only [source,loc]
  cases p.follow path <;> simp

theorem attributed {p : Site} (ok : p.Scoped) {s : Span} {path : List ℕ}
    (loc : s.path = some path) (checked : source p s = true) :
    ∃ q, atPath p.code path = some q.code ∧ q.Scoped ∧ s.kind ∈ names q := by
  obtain ⟨q,hit,kind⟩ := (source_iff loc).mp checked
  exact ⟨q, by rw [← Focus.forget,hit]; rfl, Focus.path_scoped ok hit, kind⟩

/-- A deferred exit retains the path of its occurrence, independently
of how far the bytes have moved. Wrapper ranges have no path. -/
def relocate (byBytes : ℕ) (under : List ℕ) (s : Span) : Span :=
  {s with offset := byBytes + s.offset, path := s.path.map (under ++ ·)}

theorem relocate_source {p q : Site} {under : List ℕ} (here : p.follow under = some q)
    (n : ℕ) (s : Span) : source p (relocate n under s) = source q s := by
  cases h : s.path <;> simp [relocate,source,h,Focus.graft here]

theorem relocate_twice (i j : ℕ) (a b : List ℕ) (s : Span) :
    relocate i a (relocate j b s) = relocate (i+j) (a++b) s := by
  cases h : s.path <;> simp [relocate,h,Nat.add_assoc]

/-- The order of laid-out branches can change. One source location may
also emit any number of spans, including zero. -/
theorem layout_sources {p q : Site} {under : List ℕ} (here : p.follow under = some q)
    (n : ℕ) (xs : List Span) :
    (xs.map (relocate n under)).all (source p) = xs.all (source q) := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simp only [List.map_cons,List.all_cons,relocate_source here,ih]

end Mettapedia.Machines.TIsa.FundedLoop.Origins
