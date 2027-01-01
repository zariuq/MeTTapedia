module

public import Mettapedia.Machines.TIsa.EquationCompiler.CollatzMachine
public import Mettapedia.Machines.TIsa.Places.Total

/-!
# Physical register placement of the checked Collatz walk

The status, memory and receipt are read from the actual physical
return. Any injective choice of homes works. The concrete instance
places the twelve logical registers in the first twelve of sixteen,
with arbitrary initial contents for the remaining four and all flags.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Collatz.Physical

open SourceSyntax (Reg)
open Places (Frame pass)
open Region (regs cpu emitted program layout physical payload)

variable {P F : Type}

/-- Read the four live parameters and the byte region directly from
the placed state. -/
def slots (homes : Reg ↪ P) (t : Frame P F) : RegionWords.Store 4 :=
  ⟨fun j => t.cpu.reg (homes (regs j)), t.regions, t.cpu.memory, t.budget, t.spent⟩

def Observed [DecidableEq P] (homes : Reg ↪ P) (m : Frame P F) (r : Report (Fin 4) Word) :=
  ∃ c t, emitted = some c ∧
    Places.Homes.program homes c pass m = some (.returned .completed (Image.code r.stop) t) ∧
    payload (slots homes t) r.stop ∧ t.spent.toNat = r.spent

theorem placed_iff [DecidableEq P] {homes : Reg ↪ P} {m : Frame P F}
    {budget : Word} {p : Inputs Word}
    (entry : Places.Fits (Places.Homes.bank homes) (cpu budget p) m) (r : Report (Fin 4) Word) :
    Observed homes m r ↔ Region.Observed budget p r := by
  constructor
  · rintro ⟨c,t,made,run,result,bill⟩
    have steps := (Places.homes_iff homes layout (physical budget p)
      (cmd := program) (σ := RegionWords.Expr.var) made entry
      (y := slots homes t) (sig := .ret .completed (Image.code r.stop))).mpr
      (by rw [run]; rfl)
    obtain ⟨u,same,exec⟩ := (RegionWords.Cmd.execution_iff layout
      (physical budget p) made).mp steps
    refine ⟨c,u,made,exec,?_,?_⟩
    · rw [same]
      exact result
    · change (RegionWords.snapshot regs u).heap.spent.toNat = _
      rw [same]
      exact bill
  · rintro ⟨c,u,made,exec,result,bill⟩
    have steps := (RegionWords.Cmd.execution_iff layout (physical budget p)
      (c := program) (σ := RegionWords.Expr.var) made
      (y := RegionWords.snapshot regs u) (signal := .ret .completed (Image.code r.stop))).mpr
      ⟨u,rfl,exec⟩
    have placed := (Places.homes_iff homes layout (physical budget p) made entry).mp steps
    obtain ⟨out,run,finish⟩ := Option.map_eq_some_iff.mp placed
    cases out with
    | continuing => cases finish
    | returned tag value t =>
      change Structured.Flow.returned tag value (slots homes t) =
        .returned .completed (Image.code r.stop) (RegionWords.snapshot regs u) at finish
      injection finish with status code same
      subst tag value
      refine ⟨c,t,made,run,?_,?_⟩
      · rw [same]
        exact result
      · change (slots homes t).heap.spent.toNat = _
        rw [same]
        exact bill

def firstTwelve : Reg ↪ Fin 16 :=
  ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (fun x : Fin 16 => x.val) h)⟩

def load (budget : Word) (p : Inputs Word) (spare : Fin 16 → Word) (flags : F → Bool) :
    Frame (Fin 16) F :=
  let s := cpu budget p
  let read := fun j : Fin 16 => if h : j.val < 12 then s.registers ⟨j.val,h⟩ else spare j
  ⟨⟨read,flags,s.memory⟩,s.regions,s.frame,s.budget,s.spent⟩

theorem ready (budget : Word) (p : Inputs Word) (spare : Fin 16 → Word) (flags : F → Bool) :
    Places.Fits (Places.Homes.bank firstTwelve) (cpu budget p) (load budget p spare flags) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  intro i _
  change some (if h : i.val < 12 then (cpu budget p).registers ⟨i.val,h⟩
    else spare (firstTwelve i)) = _
  rw [dite_eq_left i.isLt]

/-- Every input, allowance, assignment of spare words and set of
condition bits admits precisely one reading of the physical return. -/
theorem correct (budget : Word) (p : Inputs Word) (spare : Fin 16 → Word)
    (flags : F → Bool) (r : Report (Fin 4) Word) :
    Observed firstTwelve (load budget p spare flags) r ↔
      r = encodeReport (calls walk budget.toNat (decode p)) :=
  (placed_iff (ready budget p spare flags) r).trans (Region.correct budget p r)

theorem equation (budget : Word) (p : Inputs Word) (spare : Fin 16 → Word)
    (flags : F → Bool) :
    Observed firstTwelve (load budget p spare flags)
      (calls (written Checked.reference).eval budget.toNat p) :=
  (placed_iff (ready budget p spare flags) _).mpr (Region.equation budget p)

end Mettapedia.Machines.TIsa.EquationCompiler.Collatz.Physical
