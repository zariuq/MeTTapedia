module

public import Mettapedia.Machines.TIsa.Realization.Selection

/-!
# Selecting a checked addition on RV64I

Both offerings execute in the decoded RV64I machine. A known nonnegative
second argument admits the two-instruction path. Otherwise the general
four-instruction path remains available. The selector is a specialization
rule. A runtime sign test and any subsequent placement costs would have
to be charged separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Realization

open CheckedRealizations SourceSyntax
open _root_.CategoryTheory

namespace CheckedPlacement

/-- An operation with its actual input placement, for any target family
including x86-64. The two ports expose the operands, sum and overflow. -/
noncomputable def offer {Image : Type} (arch : Image → Target) (p : Image)
    [Runs (arch p)] {op : Checked} (plan : BranchRealization (arch p) op)
    (live : Usable plan) (s : (arch p).Machine) (a b : Word) (ok : plan.Ready s a b) :
    Candidate arch (action op) (a,b) where
  image := p
  runs := inferInstance
  entry := start plan live
  exit := finish plan live
  input := Equiv.refl _
  output := Equiv.refl _
  path := Quiver.Path.cons .nil (generator plan live)
  initial := ⟨s, (show ∃ x : Word × Word, plan.Ready s x.1 x.2 from ⟨(a,b),ok⟩)⟩
  ready := ok
  computes := rfl

theorem offer_count {Image : Type} (arch : Image → Target) (p : Image)
    [Runs (arch p)] {op : Checked} (plan : BranchRealization (arch p) op)
    (live : Usable plan) (s : (arch p).Machine) (a b : Word) (ok : plan.Ready s a b) :
    (offer arch p plan live s a b ok).instructions = plan.count := by
  change (machine (Quiver.Path.cons .nil (generator plan live))).cost _ = _
  rw [single]
  rfl

end CheckedPlacement

namespace SelectedAddition

open RV64Checked RV64Checked.Controls CheckedPlacement

def short : RV64Checked.Program := fun pc =>
  if pc = 0x1000 then some (.add 5 10 11)
  else if pc = 0x1004 then some (.blt 5 10 64#13) else none

theorem short_placed : Placed short 0x1000 (nonnegativeBlock 5 10 11 64#13) := by
  intro i hi
  have bound : i < 2 := by simpa [nonnegativeBlock] using hi
  rcases i with _|_|i
  · decide +revert
  · decide +revert
  · omega

abbrev Choice (a b : Word) := Candidate rv64 (action .sadd) (a,b)

noncomputable def full (a b : Word) : Choice a b :=
  offer rv64 sumProgram
    (rv64Realization .sadd _ 0x1000 5 10 11 6 7 64#13 sum_registers sum_placed (by decide))
    (riscv _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide)) (operands a b) a b
    ⟨rfl,by decide,by decide,by simp [Hart.read,operands],by simp [Hart.read,operands]⟩

noncomputable def fast (a b : Word) (positive : b.slt 0#64 = false) : Choice a b :=
  offer rv64 short
    (rv64NonnegativeRealization _ 0x1000 5 10 11 64#13 (by decide) (by decide)
      short_placed (by decide))
    (nonnegative _ _ _ _ _ _ _ _ _ _ (by decide) (by decide)) (operands a b) a b
    ⟨rfl,by decide,by decide,by simp [Hart.read,operands],by simp [Hart.read,operands],positive⟩

noncomputable def selected (a b : Word) : Choice a b :=
  Selection.choose Candidate.instructions (full a b)
    [if ok : b.slt 0#64 = false then some (fast a b ok) else none]

theorem full_cost (a b : Word) : (full a b).instructions = 4 := by
  unfold full
  exact offer_count rv64 sumProgram _ _ (operands a b) a b _

theorem fast_cost (a b : Word) (ok : b.slt 0#64 = false) : (fast a b ok).instructions = 2 := by
  unfold fast
  exact offer_count rv64 short _ _ (operands a b) a b _

theorem selected_cost (a b : Word) :
    (selected a b).instructions = if b.slt 0#64 then 4 else 2 := by
  cases h : b.slt 0#64 <;> simp [selected,h,Selection.choose,fast_cost,full_cost]

theorem execution (a b : Word) :
    let c := selected a b
    let turns := if b.slt 0#64 then 4 else 2
    run c.image turns c.initial.val = some (c.segment.arrive c.initial).val ∧
    c.exit.shows (c.segment.arrive c.initial).val (c.output.symm (a+b,a.saddOverflow b)) := by
  have e := (selected a b).executes
  rw [selected_cost] at e
  exact e

/-- On a negative addend the short block takes the wrong edge.
The wrapped sum still agrees. -/
theorem negative :
    let h := operands 5 (-1)
    let result := run short 2 h
    result.map (fun after => (after.read 5, after.pc)) = some (4,0x1044) ∧
    (5#64).saddOverflow (-1) = false ∧ (selected 5 (-1)).instructions = 4 := by
  dsimp only
  rw [selected_cost]
  decide

/-- A fixed cost at a boundary can reverse the decision. -/
theorem price_matters (a b : Word) (ok : b.slt 0#64 = false) :
    let price := fun c : Choice a b => c.instructions + (if c.instructions = 2 then 3 else 0)
    Selection.choose price (full a b) [some (fast a b ok)] = full a b := by
  simp [Selection.choose,full_cost,fast_cost]

end SelectedAddition
end Mettapedia.Machines.TIsa.Realization
