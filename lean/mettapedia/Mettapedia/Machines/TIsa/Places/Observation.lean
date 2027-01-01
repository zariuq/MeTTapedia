module

public import Mettapedia.Machines.TIsa.Places.Assembly
public import Mettapedia.Machines.TIsa.RegionWordsCorrectness

/-!
# A source observation all the way to physical places

A continuation can observe a different subset of registers than a
return. Both always observe the payload or fall-through, the complete
store and the charge. When the caller requests all lexical variables
at either destination the result composes directly with the
region-word compiler, in both directions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop


variable {P F E α : Type} {a b r : Edge P F}

/-- Observable memories, results and charges can be combined with any
function of the live logical values at that edge. -/
def Respects (edge : Edge P F) (f : State → α) : Prop :=
  ∀ ⦃s t⦄, WordLiveness.Agree edge.live s t → f s = f t

def observe (next ret : State → α) : Flow → Structured.Flow α
  | .continuing s => .continuing (next s)
  | .returned tag value s => .returned tag value (ret s)

def readExit (b r : Edge P F) (next ret : State → α) :
    Structured.Flow (Frame P F) → Structured.Flow α
  | .continuing m => .continuing (next (b.read m))
  | .returned tag value m => .returned tag value (ret (r.read m))

theorem Matches.observe_eq {next ret : State → α} {x y}
    (h : Matches b r x y) (hn : Respects b next) (hr : Respects r ret) :
    y.map (readExit b r next ret) = some (observe next ret x) := by
  cases h with
  | next ready => simp only [Option.map_some, readExit, observe, hn ready.read]
  | ret ready => simp only [Option.map_some, readExit, observe, hr ready.read]

/-- Every assembled program gives exactly the chosen observation. A
target with an unavailable operand could not satisfy the conclusion. -/
theorem Emits.observation_iff {ops : E → Block} {x : Extended.Form E} {t : RegionCode P F}
    {s m} {next ret : State → α}
    (h : Emits ops r x a b b t) (ready : Fits a s m)
    (hn : Respects b next) (hr : Respects r ret) (out : Structured.Flow α) :
    observe next ret ((Extended.meaning ops x).close.run s) = out ↔
      (t pass m).map (readExit b r next ret) = some out := by
  rw [(h.program ready).observe_eq hn hr, Option.some.injEq]

open RegionWords

variable {n : ℕ} {ρ : RegionWords.Places n}

theorem locals (keep : ∀ i, ρ i ∈ a.live) : Respects a (snapshot ρ) := by
  intro s t same
  have vars : (fun i => s.registers (ρ i)) = (fun i => t.registers (ρ i)) :=
    funext fun i => same.registers _ (keep i)
  rw [snapshot, snapshot, vars, same.regions, same.memory, same.budget, same.spent]

def finish (y : Store n) : Signal false → Structured.Flow (Store n)
  | .next => .continuing y
  | .ret tag value => .returned tag value y

private theorem snapshot_iff (y : Store n) (sig : Signal false) (f : Flow) :
    (∃ t, snapshot ρ t = y ∧ f = sig.finish (.ofStmt .skip) t) ↔
      observe (snapshot ρ) (snapshot ρ) f = finish y sig := by
  cases sig <;> cases f <;>
    simp [Signal.finish, Block.ofStmt, execute_skip, observe, finish, and_assoc, and_comm]

/-- A scoped command can fail partway through its execution. The
observation includes the precise state at that return, with the
charges paid so far, together with the status and return word. -/
theorem compiled_iff {k : ℕ} {cmd : Cmd k false} {σ : Subst k n}
    {free : List Reg} {code : Code} {s : State} {m : Frame P F} {x y : Store n}
    {sig : Signal false} {target : RegionCode P F}
    (available : RegionWords.Layout ρ free) (source : Realizes ρ x s)
    (compile : cmd.compile σ ρ free = some code)
    (placed : Emits Empty.elim r code a b b target) (entry : Fits a s m)
    (normal : ∀ i, ρ i ∈ b.live) (ret : ∀ i, ρ i ∈ r.live) :
    Run σ.meaning cmd x y sig ↔
      (target pass m).map (readExit b r (snapshot ρ) (snapshot ρ)) = some (finish y sig) := by
  rw [Cmd.execution_iff available source compile, snapshot_iff]
  exact placed.observation_iff entry (locals normal) (locals ret) _

end Mettapedia.Machines.TIsa.Places
