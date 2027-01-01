module

public import Mettapedia.Machines.TIsa.Realization.Paths

/-!
# Execution laws for x86-64 and RV64I paths

Both targets satisfy zero-step identity and composition by addition
of executed instruction counts. The former uses the fetched x86
machine. The latter uses the decoded RV64I model with a fixed program.
Each checked operation produces a wrapped word and a separate overflow
decision. The caller decides which of these outputs it exposes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Realization

open CheckedRealizations (Target BranchRealization rv64 x86)
open SourceSyntax (Checked)

open _root_.X86Registers X86RegisterRefinement X86Execution
open X86PlacedScalar (handlers)
local instance : MemoryPrimitives := X86Memory.ordinary

instance rvRuns (program : RV64Checked.Program) : Runs (rv64 program) where
  zero _ := rfl
  then_steps := by
    intro i j a b c first second
    change RV64Checked.Hart at a b c
    change RV64Checked.run program i a = some b at first
    change RV64Checked.run program (i+j) a = some c
    induction i generalizing a with
    | zero =>
      rw [RV64Checked.run] at first
      cases first
      rw [Nat.zero_add]
      exact second
    | succ i ih =>
      rw [Nat.succ_add, RV64Checked.run]
      rw [RV64Checked.run] at first
      cases known : program a.pc <;> rw [known] at first
      · contradiction
      · exact ih first

section Intel

variable (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)

theorem x86_steps (n : ℕ) (s t : State) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    (x86 other extra vector).steps n s = some t ↔
      (X86FuelPrefix.fetches n).run s = .ok () t := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  unfold x86
  cases h : (X86FuelPrefix.fetches n).run s with
  | error => simp [h]
  | ok x next => cases x; simp [h]

instance x86Runs : Runs (x86 other extra vector) where
  zero s := (x86_steps other extra vector 0 s s).mpr (X86FuelPrefix.fetches_zero s)
  then_steps := by
    intro i j a b c first second
    apply (x86_steps other extra vector _ _ _).mpr
    exact @X86FuelPrefix.fetches_then (handlers other extra) vector i j a b c
      ((x86_steps other extra vector _ _ _).mp first)
      ((x86_steps other extra vector _ _ _).mp second)

end Intel

section Operation

variable {T : Target} {p q : Port T}

/-- Obtain the next input by running the target. An arbitrary choice
of a postcondition witness cannot affect the selected machine state. -/
noncomputable def realize (f : p.Value → q.Value) (cost : p.site.Input → ℕ)
    (reaches : ∀ s : p.site.Input, ∀ x, p.shows s.val x →
      ∃ t, T.steps (cost s) s.val = some t ∧ q.shows t (f x)) :
    Operation p q :=
  let step (s : p.site.Input) := reaches s (p.read s) (p.read_spec s)
  let arrive (s : p.site.Input) : q.site.Input :=
    ⟨Classical.choose (step s),_,(Classical.choose_spec (step s)).2⟩
  { action := f
    machine := ⟨cost, arrive, fun s => (Classical.choose_spec (step s)).1⟩
    sound := by
      intro s x seen
      rw [← p.unique (p.read_spec s) seen]
      exact (Classical.choose_spec (step s)).2 }

theorem single {p q : Port T} [Runs T] (op : Operation p q) :
    machine (Quiver.Path.cons .nil op) = op.machine := by
  ext s
  · exact Nat.zero_add _
  · rfl

end Operation

namespace CheckedPlacement

variable {T : Target} {op : Checked} (plan : BranchRealization T op)

/-- The input placement must expose the operands unambiguously, and
must have a real entry state. Aliased inputs need not allow every pair. -/
structure Usable : Prop where
  active : ∃ s a b, plan.Ready s a b
  unique : ∀ s a b c d, plan.Ready s a b → plan.Ready s c d → a = c ∧ b = d

def start (valid : Usable plan) : Port T where
  Value := Word × Word
  shows s x := plan.Ready s x.1 x.2
  unique := by
    intro s x y left right
    obtain ⟨a,b⟩ := valid.unique s _ _ _ _ left right
    exact Prod.ext a b
  inhabited := by
    obtain ⟨s,a,b,h⟩ := valid.active
    exact ⟨s,(a,b),h⟩

def finish (valid : Usable plan) : Port T where
  Value := Word × Bool
  shows s x := plan.Result s x.1 ∧ plan.At x.2 s
  unique := by
    rintro s ⟨a,e⟩ ⟨b,f⟩ ⟨left,here⟩ ⟨right,there⟩
    refine Prod.ext (plan.result_unique s _ _ left right) ?_
    cases e <;> cases f <;> first | rfl | exact (plan.edges_apart s here there).elim |
      exact (plan.edges_apart s there here).elim
  inhabited := by
    obtain ⟨s,a,b,h⟩ := valid.active
    obtain ⟨t,_,value,flag⟩ := plan.realizes s a b h
    exact ⟨t,(_, _),value,flag⟩

def action (op : Checked) (x : Word × Word) : Word × Bool :=
  (op.evaluate x.1 x.2, op.overflows x.1 x.2)

noncomputable def generator (valid : Usable plan) :
    Operation (start plan valid) (finish plan valid) :=
  realize (action op) (fun _ => plan.count)
    (fun s x ready => plan.realizes s.val x.1 x.2 ready)

end CheckedPlacement
end Mettapedia.Machines.TIsa.Realization
