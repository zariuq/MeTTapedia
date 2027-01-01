module

public import Mettapedia.Machines.TIsa.Places.Save
public import Mettapedia.Machines.TIsa.FundedEmbedding

/-!
# Reading an edge of a placed program

Every incoming edge supplies the words demanded at that occurrence.
A layout is an interpretation, including masks, flag predicates and
effective addresses. The machine carries no mirror of the logical
registers. A missing physical operand is distinct from a guest fault.

A normal edge and a return can expose different words. In either
case the bytes, capabilities, frame, allowance and receipt agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop

variable {P F : Type}

/-- The physical state, including the boundary of the call. -/
structure Frame (P F : Type) where
  cpu : Machine P F
  regions : Region → Capability
  frame : Fin 24 → Word
  budget : Word
  spent : Word

structure Edge (P F : Type) where
  layout : Layout P F
  live : Finset Reg

/-- Only defined reads of live places may be consumed by the target. -/
structure Fits (a : Edge P F) (s : State) (m : Frame P F) : Prop where
  words : Holds a.layout s m.cpu a.live
  regions : m.regions = s.regions
  frame : m.frame = s.frame
  memory : m.cpu.memory = s.memory
  budget : m.budget = s.budget
  spent : m.spent = s.spent

def Edge.read (a : Edge P F) (m : Frame P F) : State :=
  ⟨fun r => ((a.layout r).get m.cpu).getD 0,
    m.regions, m.frame, m.cpu.memory, m.budget, m.spent⟩

variable {a b c d r : Edge P F} {s : State} {m : Frame P F}

theorem Fits.read (h : Fits a s m) : WordLiveness.Agree a.live s (a.read m) := by
  refine ⟨⟨h.regions.symm, h.frame.symm, h.memory.symm, h.budget.symm, h.spent.symm⟩, ?_⟩
  intro v hv
  simp [Edge.read, h.words v hv]

/-- At a join a smaller demand suffices if the surviving places have
the same interpretations. They may have different representations. -/
def Supplies (a b : Edge P F) : Prop :=
  b.live ⊆ a.live ∧ ∀ v ∈ b.live, ∀ m, (b.layout v).get m = (a.layout v).get m

theorem Fits.supply (h : Fits a s m) (ok : Supplies a b) : Fits b s m :=
  ⟨fun v hv => (ok.2 v hv _).trans (h.words v (ok.1 hv)),
   h.regions, h.frame, h.memory, h.budget, h.spent⟩

theorem Fits.paid (h : Fits a s m) (units : BitVec 32) :
    Fits a (pay s units) {m with spent := m.spent + units.zeroExtend 64} :=
  ⟨h.words, h.regions, h.frame, h.memory, h.budget, congrArg (· + units.zeroExtend 64) h.spent⟩

/-- The arithmetic in the target can be independent of any virtual
register file. A missing place is a stuck target, never a guest exit. -/
abbrev Action (P F : Type) := Frame P F → Option (Structured.Flow (Frame P F))
abbrev RegionCode (P F : Type) := Action P F → Action P F

def pass : Action P F := fun m => some (.continuing m)

def abortAt (tag : ExitStatus) : Action P F :=
  fun m => some (.returned tag tag.word m)

def follow (x : Option (Structured.Flow (Frame P F))) (k : Action P F) :
    Option (Structured.Flow (Frame P F)) :=
  match x with
  | none => none
  | some (.continuing t) => k t
  | some (.returned tag value t) => some (.returned tag value t)

def append (x y : Action P F) : Action P F := fun m => follow (x m) y

inductive Matches (b r : Edge P F) :
    Flow → Option (Structured.Flow (Frame P F)) → Prop
  | next {s : State} {m : Frame P F} (ready : Fits b s m) : Matches b r (.continuing s) (some (.continuing m))
  | ret {tag : ExitStatus} {value : Word} {s : State} {m : Frame P F} (ready : Fits r s m) :
      Matches b r (.returned tag value s) (some (.returned tag value m))

/-- The exit edge includes every word the caller chooses to inspect,
which can be an empty set on faults and returns. -/
def Runs (a b r : Edge P F) (code : Block) (target : Action P F) : Prop :=
  ∀ ⦃s m⦄, Fits a s m → Matches b r (code.run s) (target m)

/-- A body has two different non-returning destinations. Normal
fall-through reaches the back edge. LEAVE jumps to the outer block. -/
def Connects (a b c r : Edge P F) (code : OpenBlock) (target : RegionCode P F) : Prop :=
  ∀ ⦃k t⦄, Runs b c r k t → Runs a c r (code.plug k) (target t)

theorem Matches.following {u v} (h : Matches a r u v) (p : State → Flow) (q : Action P F)
    (k : ∀ ⦃s m⦄, Fits a s m → Matches b r (p s) (q m)) :
    Matches b r (u.thenContinue p) (follow v q) := by
  cases h with
  | next ready => exact k ready
  | ret ready => exact .ret ready

theorem Runs.skip : Runs a a r (.ofStmt .skip) pass :=
  fun _ _ h => .next h

theorem Runs.seq {x y : Block} {u v : Action P F}
    (i : Runs a b r x u) (j : Runs b c r y v) :
    Runs a c r (x.seq y) (append u v) :=
  fun _ _ h => (i h).following _ _ j

theorem Runs.atom {x : Block} {u : Action P F} (h : Runs a b r x u) :
    Connects a b c r (.atom x) (append u) :=
  fun _ _ later => h.seq later

theorem Connects.close {x : OpenBlock} {u : RegionCode P F} (h : Connects a b b r x u) :
    Runs a b r x.close (u pass) := h Runs.skip

theorem Connects.seq {x y : OpenBlock} {u v : RegionCode P F}
    (i : Connects a b b r x u) (j : Connects b c d r y v) :
    Connects a c d r (.seq x.close y) (fun k => append (u pass) (v k)) :=
  fun _ _ later => i.close.seq (j later)

theorem Connects.leave : Connects a b a r .leave (fun _ => pass) :=
  fun _ _ _ => Runs.skip

theorem Connects.weaken {x : OpenBlock} {u : RegionCode P F} (ok : Supplies a b)
    (h : Connects b c d r x u) : Connects a c d r x u :=
  fun _ _ k _ _ ready => h k (ready.supply ok)

end Mettapedia.Machines.TIsa.Places
