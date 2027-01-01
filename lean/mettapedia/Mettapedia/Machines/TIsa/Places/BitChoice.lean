module

public import Mettapedia.Machines.TIsa.Places.Deferred
public import Mettapedia.Machines.TIsa.Places.Total

/-!
# A bit test with two live results

A three-name program can run with one data register and one flag.
It returns the original word if the mask clears every set bit, and
the masked word otherwise. Both demanded reads matter: a stale
flag or a forgotten mask can independently corrupt the answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop


namespace BitChoice

variable {P F : Type} [DecidableEq F]

def input (p : P) : Edge P F := ⟨fun _ => register p, {1}⟩
def exitEdge : Edge P F := ⟨fun _ => literal 0, ∅⟩

def source (k : Word) : Extended.Form Empty :=
  .seq (Extended.literal (.plain .band .u64) 2 1 k)
    (.seq (.instruction (Instr.compare .equal .u64 3 2 (.immediate 0)).toStore)
      (.branch 3 (.ret .completed 1) (.ret .completed 2)))

def target (p : P) (f : F) (k : Word) : RegionCode P F := fun next =>
  append (append pass pass)
    (append (append (compareFlag f .equal (masked (register p) k) 0) pass)
      (choose (truth f)
        (append (result .completed (register p)) next)
        (append (result .completed (masked (register p) k)) next)))

omit [DecidableEq F] in
theorem noLive (a : Edge P F) : Supplies a exitEdge :=
  ⟨Finset.empty_subset _, fun i hi => (Finset.notMem_empty i hi).elim⟩

theorem placed (p : P) (f : F) (k : Word) :
    Emits Empty.elim exitEdge (source k) (input p) exitEdge exitEdge (target p f k) := by
  let a : Edge P F := (input p).define 2 (masked (register p) k)
  let b := a.define 3 (truth f)
  have noFlags : ∀ m, Protected a.layout m (a.live.erase 3) {.flag f} := by
    intro m i _
    by_cases eq : i = 2 <;>
      simp [a, Edge.define, input, eq, register, View.map, View.reg, masked]
  have first : Runs (input p) a exitEdge _ _ :=
    Runs.masked 2 1 k (by simp [input])
  have second : Runs a b exitEdge _ _ :=
    Runs.flag f .equal 3 2 0 (by simp [a, Edge.define]) noFlags
  have cmp : Emits Empty.elim exitEdge (.instruction
      (Instr.compare .equal .u64 3 2 (.immediate 0)).toStore) a b b _ :=
    .word _ second
  have y : Emits Empty.elim exitEdge (.ret .completed 1) b exitEdge exitEdge _ :=
    .ret _ (by simp [b, a, input, Edge.define]) (noLive _)
  have n : Emits Empty.elim exitEdge (.ret .completed 2) b exitEdge exitEdge _ :=
    .ret _ (by simp [b, a, input, Edge.define]) (noLive _)
  have endBlock := Emits.branch (test := 3) (by simp [b, Edge.define]) (noLive _) y n
  exact Emits.seq (.immediate first) (Emits.seq cmp endBlock)

def answer (x k : Word) : Word :=
  if x &&& k = 0 then x else x &&& k

theorem returns (p : P) (f : F) (k : Word) (m : Frame P F) :
    target p f k pass m = some (.returned .completed (answer (m.cpu.reg p) k)
      {m with cpu := m.cpu.putFlag f ((m.cpu.reg p &&& k) == 0)}) := by
  simp [target, append, pass, follow, compareFlag, choose, result, masked, truth,
    register, View.map, View.reg, View.flag, Comparison.evaluate, Machine.putFlag, booleanWord, answer]
  split <;> simp_all

/-- Two distinct hazards. With x = 5, k = 3, the mask leaves 1.
Taking the wrong edge or using the bare operand on the correct edge
gives 5 instead. With x = 4 the other branch really is required. -/
theorem controls :
    answer 5 3 = 1 ∧ answer 5 3 ≠ 5 ∧ answer 4 3 = 4 ∧
    answer 4 3 ≠ (4#64 &&& 3) := by decide

end BitChoice

end Mettapedia.Machines.TIsa.Places
