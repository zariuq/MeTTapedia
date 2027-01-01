module

public import Mettapedia.Machines.TIsa.EquationCompiler.Calls
public import Mettapedia.Machines.TIsa.EquationCompiler.Frame

/-!
# Entry, back edge, pause and handoff

The loop carries the physical places through every paid back edge.
The source constructs fresh parameter values by simultaneous assignment.
The report retains the state before an unsuccessful turn as a semantic
witness. A caller only needs the charge and the public frame at entry
to recover it. The same equation can use a different placement and
arbitrary scratch contents at every resumed entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler

variable {X L V : Type} {n : Nat}

def loop [DecidableEq L] (code : Turn L V) (ρ : Layout X L) :
    Nat → Nat → (L → V) → Report X V
  | 0, spent, s => ⟨spent,.pause (ρ.read s)⟩
  | k+1, spent, s =>
    match code.run s with
    | .answer v => ⟨spent+1,.answer v⟩
    | .elsewhere => ⟨spent+1,.returnToSource (ρ.read s)⟩
    | .again t => loop code ρ k (spent+1) t

theorem loop_calls [DecidableEq X] [DecidableEq L] (b : Body V X) (valid : b.Valid)
    (ρ : Layout X L) (budget spent : Nat) (s : L → V) :
    loop (b.compile ρ) ρ budget spent s =
      (calls b.eval budget (ρ.read s)).charge spent := by
  induction budget generalizing spent s with
  | zero => simp [loop,calls,Report.charge]
  | succ k ih =>
    rw [loop,calls,← b.turn valid ρ s]
    cases (b.compile ρ).run s with
    | answer | elsewhere => rfl
    | again t => exact (ih (spent+1) t).trans (Report.sum _ _ _).symm

/-- Only the prefix of a frame is promised on handoff. -/
structure Slice (n : Nat) (V : Type) where
  budget : Nat
  room : Room
  separate : n ≤ room.behind
  scratch : Place → V

namespace Slice

def initial (slice : Slice n V) (args : Fin n → V) : Place → V
  | .frame i => if h : i < n then args ⟨i,h⟩ else slice.scratch (.frame i)
  | .reg i => slice.scratch (.reg i)

def start (slice : Slice n V) (args : Fin n → V) :=
  slice.room.load n (slice.initial args)

theorem reserved (slice : Slice n V) (args : Fin n → V) (i : Fin n) :
    slice.start args (.frame i.val) = args i := by
  rw [start,Room.load_keeps (Nat.lt_of_lt_of_le i.isLt slice.separate)]
  simp [initial]

theorem loads (slice : Slice n V) (args : Fin n → V) :
    (slice.room.opened n).read (slice.start args) = args := by
  rw [start,Room.started]
  funext i
  simp [Room.parameters,initial]

def launch (slice : Slice n V) (b : Body V (Fin n)) (args : Fin n → V) : Report (Fin n) V :=
  let places := slice.room.opened n
  loop (b.compile places) places slice.budget 0 (slice.start args)

/-- Correct at every arity, register limit, starting valuation and allowance. -/
theorem correct (slice : Slice n V) (b : Body V (Fin n)) (ok : b.Valid) (args : Fin n → V) :
    slice.launch b args = calls b.eval slice.budget args := by
  unfold launch
  rw [loop_calls _ ok,Report.zero,loads]

theorem untouched (slice : Slice n V) (b : Body V (Fin n)) (args : Fin n → V)
    (writes : List (Place × V))
    (allowed : ∀ p ∈ writes, p.1 ∈ (b.compile (slice.room.opened n)).writes) (i : Fin n) :
    writes.foldl (fun s p => Function.update s p.1 p.2)
      (slice.start args) (.frame i.val) = args i := by
  rw [unchanged_prefix _ _ allowed (b.prefix _ _ (Nat.lt_of_lt_of_le i.isLt slice.separate))]
  exact slice.reserved _ _

/-- The witness on handoff is obtainable without publishing any of
the intermediate register or spill writes. -/
theorem replay (slice : Slice n V) {b : Body V (Fin n)} (ok : b.Valid)
    {args before : Fin n → V}
    (failed : (slice.launch b args).stop = .returnToSource before) :
    let k := (slice.launch b args).spent
    0 < k ∧ k ≤ slice.budget ∧
    ({slice with budget := k-1}).launch b args = ⟨k-1,.pause before⟩ ∧
    b.eval before = .elsewhere := by
  rw [correct _ _ ok] at failed ⊢
  obtain ⟨pos,again,last⟩ := recover failed
  exact ⟨pos,paid _ _ _,(correct _ _ ok _).trans again,last⟩

end Slice

def more (b : Body V (Fin n)) (r : Report (Fin n) V) (slice : Slice n V) :
    Report (Fin n) V :=
  match r.stop with
  | .pause args => (slice.launch b args).charge r.spent
  | _ => r

theorem resume_eq (b : Body V (Fin n)) (ok : b.Valid)
    (r : Report (Fin n) V) (slice : Slice n V) :
    more b r slice = resume b.eval r slice.budget := by
  unfold more resume
  cases r.stop <;> simp only [Slice.correct _ _ ok]

theorem runs (b : Body V (Fin n)) (ok : b.Valid) (args : Fin n → V)
    (slices : List (Slice n V)) :
    slices.foldl (more b) ⟨0,.pause args⟩ =
      calls b.eval (slices.map Slice.budget).sum args := by
  have eq : more b = fun r slice => resume b.eval r slice.budget :=
    funext fun r => funext (resume_eq b ok r)
  rw [eq,← List.foldl_map]
  simpa only [Nat.zero_add, calls] using chain b.eval args 0 (slices.map Slice.budget)

end Mettapedia.Machines.TIsa.EquationCompiler
