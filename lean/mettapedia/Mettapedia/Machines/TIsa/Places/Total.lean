module

public import Mettapedia.Machines.TIsa.Places.Instructions
public import Mettapedia.Machines.TIsa.Places.Observation

/-!
# Total assembly and substitution of better choices

There is a register implementation of every instruction tree,
including nested paid bodies, literal operands, early exits and
returns. Extensions provide the action for a single new operation.
At an occurrence where any other placement is available, both
targets give the same observation to a caller.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop Extended


variable {P F E α : Type}

namespace Homes

variable [DecidableEq P] (p : Reg ↪ P) (ops : E → Block)
  (chooseOp : ∀ i, {u : Action P F // Runs (bank p) (bank p) (bank p) (ops i) u})

/-- The subtrees of each occurrence are compiled independently. -/
def build : (code : Form E) →
    {t : RegionCode P F // Emits ops (bank p) code (bank p) (bank p) (bank p) t}
  | .skip => ⟨_, .skip⟩
  | .ret tag _ => ⟨_, .ret tag (Finset.mem_univ _) (supplies _)⟩
  | .fund k => ⟨_, .fund k (supplies _)⟩
  | .instruction i =>
    match h : i.view with
    | .inl base => by
      have eq := i.view_rebuild
      rw [h] at eq
      rw [← eq]
      exact ⟨_, .word base (word p base)⟩
    | .inr (.literal op dst src k) => by
      have eq := i.view_rebuild
      rw [h] at eq
      rw [← eq]
      exact ⟨_, .immediate (literal p op dst src k)⟩
    | .inr (.target x) => by
      have eq := i.view_rebuild
      rw [h] at eq
      rw [← eq]
      exact ⟨_, .target (chooseOp x).2⟩
    | .inr .leave => by
      have eq := i.view_rebuild
      rw [h] at eq
      rw [← eq]
      exact ⟨_, .leave⟩
    | .inr (.funded price body pause) => by
      have eq := i.view_rebuild
      rw [h] at eq
      rw [← eq]
      exact ⟨_, .funded price (build body).2 (build pause).2⟩
  | .seq x y => ⟨_, .seq (build x).2 (build y).2⟩
  | .branch _ x y => ⟨_, .branch (Finset.mem_univ _) (supplies _) (build x).2 (build y).2⟩
  | .counted i _ _ x => ⟨_, .counted (build x).2 (Finset.mem_univ _) (Finset.mem_univ _)
      (sets p i) (sets p i) (supplies _) (supplies _)⟩
  | .early i _ _ _ x => ⟨_, .early (build x).2 (Finset.mem_univ _) (Finset.mem_univ _)
      (Finset.mem_univ _) (sets p i) (sets p i) (supplies _) (supplies _)⟩
termination_by term => sizeOf term
decreasing_by
  all_goals first
    | decreasing_tactic
    | cases i <;> simp_all [Instruction.view]
      omega

/-- The word and region languages need no extra operation. -/
def program (code : Form Empty) : RegionCode P F :=
  (build (F := F) p Empty.elim (fun x => nomatch x) code).1

theorem implements (code : Form Empty) :
    Emits Empty.elim (bank p) code (bank p) (bank p) (bank p) (program (F := F) p code) :=
  (build (F := F) p Empty.elim (fun x => nomatch x) code).2

end Homes

/-- Replacing a register implementation by a different collection of
local choices is transparent for exactly the requested observations. -/
theorem Emits.replace {ops : E → Block} {x : Form E} {a b r : Edge P F}
    {Q G : Type} {a' b' r' : Edge Q G}
    {t : RegionCode P F} {u : RegionCode Q G} {s m n} {next ret : State → α}
    (i : Emits ops r x a b b t) (j : Emits ops r' x a' b' b' u)
    (left : Fits a s m) (right : Fits a' s n)
    (bn : Respects b next) (br : Respects r ret)
    (cn : Respects b' next) (cr : Respects r' ret) :
    (t pass m).map (readExit b r next ret) = (u pass n).map (readExit b' r' next ret) :=
  ((i.program left).observe_eq bn br).trans ((j.program right).observe_eq cn cr).symm

/-- This specializes the two-sided observation to a total physical
compiler. Only the hypotheses of scoped compilation and an initial
placement remain. -/
theorem homes_iff [DecidableEq P] (p : Reg ↪ P) {k n : ℕ} {ρ : RegionWords.Places n}
    {cmd : RegionWords.Cmd k false} {σ : RegionWords.Subst k n}
    {free : List Reg} {code : RegionWords.Code} {s : State} {m : Frame P F}
    {x y : RegionWords.Store n} {sig : RegionWords.Signal false}
    (available : RegionWords.Layout ρ free) (source : RegionWords.Realizes ρ x s)
    (compile : cmd.compile σ ρ free = some code) (entry : Fits (Homes.bank p) s m) :
    RegionWords.Run σ.meaning cmd x y sig ↔
      (Homes.program p code pass m).map
        (readExit (Homes.bank p) (Homes.bank p) (RegionWords.snapshot ρ) (RegionWords.snapshot ρ))
        = some (finish y sig) :=
  compiled_iff available source compile (Homes.implements p code) entry
    (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _)

end Mettapedia.Machines.TIsa.Places
