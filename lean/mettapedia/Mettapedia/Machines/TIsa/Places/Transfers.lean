module

public import Mettapedia.Machines.TIsa.Places.Edges

/-!
# Joining placed continuations

Edge moves run only on paths that reach them. In particular a return
need not move its live values through the join of the two branches.
The continuation on the normal edge may re-enter a paid loop, while
the other edge reaches an unrelated continuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop


variable {P F : Type} {a b c d r : Edge P F}

abbrev Move (P F : Type) := Frame P F → Option (Frame P F)

def transfer (move : Move P F) (action : Action P F) : Action P F :=
  fun m => (move m).bind action

def Aligns (a b : Edge P F) (move : Move P F) : Prop :=
  ∀ ⦃s m⦄, Fits a s m → ∃ n, move m = some n ∧ Fits b s n

theorem Aligns.weaken (h : Supplies a b) : Aligns a b some :=
  fun _ m ok => ⟨m, rfl, ok.supply h⟩

theorem Aligns.id : Aligns a a some := fun _ m ok => ⟨m, rfl, ok⟩

theorem Aligns.trans {f g : Move P F} (x : Aligns a b f) (y : Aligns b c g) :
    Aligns a c (fun m => (f m).bind g) := by
  intro s m ready
  obtain ⟨n, hn, next⟩ := x ready
  simp only [hn]
  exact y next

theorem Runs.first {x : Block} {u : Action P F} {f : Move P F}
    (i : Runs b c r x u) (move : Aligns a b f) : Runs a c r x (transfer f u) := by
  intro s m ready
  obtain ⟨n, hn, next⟩ := move ready
  rw [transfer, hn]
  exact i next

theorem Connects.first {x : OpenBlock} {u : RegionCode P F} {f : Move P F}
    (i : Connects b c d r x u) (move : Aligns a b f) :
    Connects a c d r x (fun k => transfer f (u k)) :=
  fun _ _ h => (i h).first move

theorem Connects.last {x : OpenBlock} {u : RegionCode P F} {f : Move P F}
    (i : Connects a b d r x u) (move : Aligns b c f) :
    Connects a c d r x (fun k => u (transfer f k)) :=
  fun _ _ h => i (h.first move)

/-- Only a demanded flag or word is read. An invalid Boolean and a
missing place give distinguishable results. -/
def choose (test : Place P F) (yes no : Action P F) : Action P F := fun m => do
  let value ← test.get m.cpu
  if value = 1 then yes m
  else if value = 0 then no m
  else abortAt .invalidInput m

theorem Connects.branch {x y : OpenBlock} {u v : RegionCode P F} {test : Reg}
    (haveTest : test ∈ a.live) (ret : Supplies a r)
    (left : Connects a b c r x u) (right : Connects a b c r y v) :
    Connects a b c r (.branch test x y) (fun k => choose (a.layout test) (u k) (v k)) := by
  intro k t later s m ready
  simp only [OpenBlock.branch, Block.branch, choose, ready.words test haveTest,
    Option.bind_eq_bind, Option.bind_some]
  split
  · exact left later ready
  · split
    · exact right later ready
    · exact .ret (ready.supply ret)

def result (tag : ExitStatus) (source : Place P F) : Action P F :=
  fun m => (source.get m.cpu).map (fun v => .returned tag v m)

theorem Runs.ret (tag : ExitStatus) {src : Reg} (available : src ∈ a.live)
    (ret : Supplies a r) :
    Runs a b r (.ofStmt (.ret tag src)) (result tag (a.layout src)) := by
  intro s m ready
  rw [result, ready.words src available]
  exact .ret (ready.supply ret)

def debitAt (units : BitVec 32) : Action P F := fun m =>
  if m.budget - m.spent < units.zeroExtend 64 then abortAt .exhausted m
  else pass {m with spent := m.spent + units.zeroExtend 64}

theorem Runs.fund (units : BitVec 32) (ret : Supplies a r) :
    Runs a a r (.ofStmt (.fund units)) (debitAt units) := by
  intro s m ready
  change Matches _ _ (WordExecution.fund s units) _
  have same : m.budget - m.spent = s.budget - s.spent := by rw [ready.budget, ready.spent]
  rw [debitAt, same, WordExecution.fund_eq]
  split
  · exact .ret (ready.supply ret)
  · exact .next (ready.paid units)

def Frame.credit (m : Frame P F) := m.budget.toNat - m.spent.toNat

def Frame.pay (m : Frame P F) (d : Funding.Grade) : Frame P F :=
  {m with spent := m.spent + d.units.zeroExtend 64}

/-- The target chooses between two destinations before the body runs.
The natural number in this definition bounds the denotation. It never
enters the physical state. -/
def turns (price : Funding.Grade) (body : RegionCode P F) (pause : Action P F) :
    ℕ → Action P F
  | 0 => pause
  | n + 1 => fun m =>
    if price.units.toNat ≤ m.credit then body (turns price body pause n) (m.pay price)
    else pause m

def funded (price : Funding.Grade) (body : RegionCode P F) (pause : Action P F) :
    Action P F := fun m => turns price body pause (m.credit / price.units.toNat) m

theorem Runs.turns (price : Funding.Grade) {x : OpenBlock} {y : Block}
    {u : RegionCode P F} {v : Action P F}
    (body : Connects a a b r x u) (pause : Runs a b r y v) (n : ℕ) :
    Runs a b r (OpenBlock.iterate price x y n) (Places.turns price u v n) := by
  induction n with
  | zero => exact pause
  | succ n ih =>
    intro s m h
    have same : m.credit = credit s := by rw [Frame.credit, h.budget, h.spent, credit]
    simp only [OpenBlock.iterate, OpenBlock.enter, Places.turns, same]
    split
    · exact body ih (h.paid price.units)
    · exact pause h

theorem Runs.funded (price : Funding.Grade) {x : OpenBlock} {y : Block}
    {u : RegionCode P F} {v : Action P F}
    (body : Connects a a b r x u) (pause : Runs a b r y v) :
    Runs a b r (OpenBlock.funded price x y) (Places.funded price u v) := by
  intro s m h
  have same : m.credit = credit s := by rw [Frame.credit, h.budget, h.spent, credit]
  rw [Places.funded, same]
  exact Runs.turns price body pause _ h

end Mettapedia.Machines.TIsa.Places
