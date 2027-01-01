module

public import Mettapedia.Machines.TIsa.FrameSelection
public import Mettapedia.Machines.ResourcePrediction

/-!
# Static estimates and executed frame reads

The syntactic estimate counts a pointer load of a base slot under
a loop, including both arms of a branch, once per occurrence. Its
saturating counter places no bound on dynamic demand. The forecast
bound instead measures closeness to the best fixed placement using
the discrepancy between the two profiles and between the two prices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FrameRegisters

open SourceSyntax WordExecution ResourceSelection Finset

def baseSlot (r : Region) : Slot := ⟨2 * r.val, by have := r.isLt; omega⟩

theorem base_stable (r : Region) : baseSlot r ≠ 21 := by
  intro eq
  have large := congrArg Fin.val eq
  simp only [baseSlot] at large
  have := r.isLt
  omega

theorem base_read (s : State) (r : Region) : s.frameWord (baseSlot r) = s.frame (baseSlot r) := by
  have other : baseSlot r ≠ 20 := by
    intro eq
    have large := congrArg Fin.val eq
    simp only [baseSlot] at large
    have := r.isLt
    omega
  simp [State.frameWord, base_stable, other]

/-- Word-slot indices corresponding to a base at byte offset 16r. -/
def bases : Finset Slot := univ.image baseSlot

def sites (key : Slot) (looped : Bool) : Stmt → ℕ
  | .instruction (.loadFrame .pointer _ i) =>
    if looped ∧ key = i ∧ i ∈ bases then 1 else 0
  | .seq x y | .branch _ x y => sites key looped x + sites key looped y
  | .counted _ _ _ x | .early _ _ _ _ x => sites key true x
  | _ => 0

def estimate (program : Stmt) (i : Slot) := min (sites i false program) (2 ^ 32 - 1)

/-- The current two-site cutoff maximizes the estimated number of
reads saved at a uniform entry price of one per base. -/
theorem estimated_best {P : Type} [DecidableEq P]
    {is : List Slot} {js : List P} {c : Stmt}
    (values : is.Nodup) (positions : js.Nodup)
    (hot : is.Pairwise (fun i j => estimate c j ≤ estimate c i)) :
    Best is.toFinset js.toFinset (estimate c) (fun _ => 1)
      (choose (estimate c) (fun _ => 1) is js) :=
  ranked values positions hot (List.pairwise_of_forall (fun _ _ => le_rfl))

theorem penalty {P : Type} {s : State} {c : Stmt} {fee quote : P → ℕ} {predict : Slot → ℕ}
    {keys : Finset Slot} {pool : Finset P} {p q : Plan Slot P}
    (best : Best keys pool predict quote p) (other : Feasible keys pool q) :
    (cost keys s c fee p : ℤ) - cost keys s c fee q ≤
      error keys (calls s c) predict + error pool fee quote := by
  have a := balance (s := s) (c := c) (fee := fee) best.1
  have b := balance (s := s) (c := c) (fee := fee) other
  have := forecast best other (calls s c) fee
  omega

end Mettapedia.Machines.TIsa.FrameRegisters
