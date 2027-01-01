module

public import Mettapedia.Machines.TIsa.Places.Transfers

/-!
# A common header for bounded loops

The bound is read at entry, even when it shares a place with the
index. Both entry paths establish the same header. The last body
can leave through the guard before the increment. Returns never
reach the guard or an edge move.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop


variable {P F : Type} {a b c d r : Edge P F}

abbrev Put (P F : Type) := Word → Move P F

def Sets (a b : Edge P F) (i : Reg) (put : Put P F) : Prop :=
  ∀ ⦃s m⦄, Fits a s m → ∀ value, ∃ n, put value m = some n ∧ Fits b (s.write i value) n

def guardAt (guard : Option (Place P F)) (k : Action P F) : Action P F :=
  match guard with
  | none => k
  | some g => choose g k pass

theorem Fits.guardAt {s m} (ready : Fits a s m) {g : Option Reg}
    (read : ∀ x ∈ g, x ∈ a.live) (ret : Supplies a r)
    (k : State → Flow) (t : Action P F) (next : Matches a r (k s) (t m)) :
    Matches a r (continueLoop s g k) (Places.guardAt (g.map a.layout) t m) := by
  cases g with
  | none => exact next
  | some x =>
    simp only [continueLoop, Option.map, Places.guardAt, choose,
      ready.words x (read x rfl), Option.bind_eq_bind, Option.bind_some]
    split
    · exact next
    · split
      · exact .next ready
      · exact .ret (ready.supply ret)

def increment (i : Place P F) (put : Put P F) (k : Action P F) : Action P F :=
  fun m => do
    let x ← i.get m.cpu
    transfer (put (x+1)) k m

def repeatBody (i : Place P F) (g : Option (Place P F))
    (put : Put P F) (body : Action P F) : ℕ → Action P F
  | 0 => pass
  | n+1 => guardAt g (append body
      (guardAt g (increment i put (repeatBody i g put body n))))

theorem Runs.repeatBody {i : Reg} {g : Option Reg} {put : Put P F}
    {body : Block} {code : Action P F} (keep : Runs a a r body code)
    (idx : i ∈ a.live) (read : ∀ x ∈ g, x ∈ a.live)
    (write : Sets a a i put) (ret : Supplies a r)
    (n : ℕ) {s m} (ready : Fits a s m) :
    Matches a r (loop body.run i g n s)
      (Places.repeatBody (a.layout i) (g.map a.layout) put code n m) := by
  induction n generalizing s m with
  | zero => exact .next ready
  | succ n ih =>
    rw [loop_succ, Places.repeatBody]
    apply ready.guardAt read ret
    apply (keep ready).following
    intro t p now
    apply now.guardAt read ret
    obtain ⟨q, set, later⟩ := write now (t.registers i + 1)
    simp only [increment, now.words i idx, transfer, set, Option.bind_eq_bind, Option.bind_some]
    exact ih later

def counted (bound : Place P F) (cap : BitVec 32) (start : Put P F)
    (i : Place P F) (g : Option (Place P F)) (put : Put P F) (body : Action P F) :
    Action P F := fun m => do
  let size ← bound.get m.cpu
  if cap.toNat < size.toNat then abortAt .unsupported m
  else transfer (start 0) (repeatBody i g put body size.toNat) m

/-- The entry and the back edge can establish the header by different
moves. This permits overwriting a dead input on the initial edge. -/
theorem Runs.counted {i n : Reg} {g : Option Reg} (cap : BitVec 32)
    {start put : Put P F} {body : Block} {code : Action P F}
    (keep : Runs b b r body code)
    (bound : n ∈ a.live) (idx : i ∈ b.live) (read : ∀ x ∈ g, x ∈ b.live)
    (init : Sets a b i start) (write : Sets b b i put)
    (before : Supplies a r) (inside : Supplies b r) :
    Runs a b r (.counted i n g cap body)
      (Places.counted (a.layout n) cap start (b.layout i) (g.map b.layout) put code) := by
  intro s m ready
  simp only [Block.counted, Places.counted, ready.words n bound, Option.bind_eq_bind, Option.bind_some]
  split
  · exact .ret (ready.supply before)
  · obtain ⟨p, set, later⟩ := init ready 0
    rw [transfer, set]
    exact keep.repeatBody idx read write inside _ later

end Mettapedia.Machines.TIsa.Places
