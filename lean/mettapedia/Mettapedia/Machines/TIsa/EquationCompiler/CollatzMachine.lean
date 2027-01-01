module

public import Mettapedia.Machines.TIsa.EquationCompiler.CollatzRegion
import Mathlib.Tactic.FinCases

/-!
# Finite Collatz visits on the t-ISA word machine

The existing region compiler builds one program for every visit. Four
registers carry the parameters and a separate four-word memory region
carries the return payload. A result can be read from the status, the
frame and the receipt alone, including after a checked handoff.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Collatz.Region

open RegionWords (Cmd Store Run Binding)
open SourceSyntax (Reg)
open WordExecution (State)
open FundedLoop (single)

def program : Cmd 4 false := Image.visit turn (publish 1)

/-- Status two carries the entire unmodified pending invocation. -/
def payload (t : Store 4) : Stop (Fin 4) Word → Prop
  | .answer v => t.heap.get frame.view 0 = some v
  | .pause p | .returnToSource p => ∀ j : Fin 4,
      t.heap.get frame.view (Image.index j.val) = some (p j)

theorem payload_unique {t : Store 4} {x y : Stop (Fin 4) Word}
    (same : Image.code x = Image.code y) (a : payload t x) (b : payload t y) : x = y := by
  cases x <;> cases y <;> simp only [Image.code] at same <;> try contradiction
  · exact congrArg Stop.answer (Option.some.inj (a.symm.trans b))
  · exact congrArg Stop.pause (funext fun j => Option.some.inj ((a j).symm.trans (b j)))
  · exact congrArg Stop.returnToSource (funext fun j => Option.some.inj ((a j).symm.trans (b j)))

theorem visit {s : Store 4} (k : Nat) (capacity : Image.Fits frame s.heap)
    (credit : s.heap.credit = k) :
    let r := calls (body Checked.machine).eval k s.locals
    ∃ t, Run Binding.slot program s t (.ret .completed (Image.code r.stop)) ∧
      payload t r.stop ∧ t.heap.spent.toNat = s.heap.spent.toNat + r.spent := by
  dsimp only
  induction k generalizing s with
  | zero =>
    have short : ¬ single.units.toNat ≤ s.heap.credit := by rw [credit]; decide
    obtain ⟨pause, all⟩ := published (tail := false) capacity 1
    exact ⟨saved s, .pauseReturn _ short pause, all, rfl⟩
  | succ k ih =>
    obtain ⟨spent, left⟩ := Image.pay_one credit
    have canPay : single.units.toNat ≤ s.heap.credit := by rw [credit]; exact Nat.succ_pos _
    have cap : Image.Fits frame (s.pay single).heap := ⟨capacity.write,capacity.room⟩
    have run : Step (s.pay single) turn ((body Checked.machine).eval s.locals) := by
      rw [machine_step]
      exact one cap
    rw [calls]
    cases h : (body Checked.machine).eval s.locals with
    | answer v =>
      rw [h] at run
      exact ⟨_, .paidReturn _ canPay run, answer_read cap v, spent⟩
    | elsewhere =>
      rw [h] at run
      exact ⟨_, .paidReturn _ canPay run, (published (tail := true) cap 2).2, spent⟩
    | again p =>
      rw [h] at run
      obtain ⟨t, rest, result, bill⟩ := ih (s := ⟨p,(s.pay single).heap⟩) cap left
      refine ⟨t, .again canPay run rest, result, ?_⟩
      rw [bill]
      dsimp only [Report.charge]
      rw [spent, Nat.add_assoc]

def regs : RegionWords.Places 4 := fun j => ⟨j.val+1,by omega⟩
def temps : List Reg := [5,6,7,8]

theorem layout : RegionWords.Layout regs temps where
  distinct := by intro i j; fin_cases i <;> fin_cases j <;> decide
  apart := by intro i; fin_cases i <;> decide
  locals := by intro i; fin_cases i <;> decide
  fresh := by decide
  reserved := by decide

def emitted := program.compile RegionWords.Expr.var regs temps

theorem compiled : ∃ c, emitted = some c :=
  Option.isSome_iff_exists.mp (by decide +kernel)

def memory (budget : Word) (p : Inputs Word) : Store 4 :=
  ⟨p,fun i => if i = 0 then ⟨0,32,.readWrite⟩ else ⟨0,0,.absent⟩,fun _ => none,budget,0⟩

def cpu (budget : Word) (p : Inputs Word) : State :=
  let heap := (memory budget p).heap
  ⟨fun i => if i = 1 then p 0 else if i = 2 then p 1 else if i = 3 then p 2
             else if i = 4 then p 3 else 0,
    heap.regions,FrameWords.record heap.regions (fun _ => 0),heap.memory,budget,0⟩

theorem physical (budget : Word) (p : Inputs Word) :
    RegionWords.Realizes regs (memory budget p) (cpu budget p) where
  vars := by intro i; fin_cases i <;> rfl
  regions := rfl
  bytes := rfl
  budget := rfl
  receipt := rfl
  coherent := FrameWords.record_coherent _ _ rfl
  valid := Nat.zero_le _
  fits := by
    intro i
    simp only [memory]
    split <;> decide

def Observed (budget : Word) (p : Inputs Word) (r : Report (Fin 4) Word) :=
  ∃ c t, emitted = some c ∧
    RegionWords.Code.run c (cpu budget p) = .returned .completed (Image.code r.stop) t ∧
    payload (RegionWords.snapshot regs t) r.stop ∧ t.spent.toNat = r.spent

theorem observed_unique {budget : Word} {p : Inputs Word} {r q : Report (Fin 4) Word}
    (first : Observed budget p r) (second : Observed budget p q) : r = q := by
  obtain ⟨c,t,made,run,read,bill⟩ := first
  obtain ⟨d,u,also,follows,other,cost⟩ := second
  obtain rfl := Option.some.inj (made.symm.trans also)
  rw [run] at follows
  injection follows with _ same states
  subst u
  cases r
  cases q
  exact congrArg₂ Report.mk (bill.symm.trans cost) (payload_unique same read other)

theorem checked (budget : Word) (p : Inputs Word) :
    Observed budget p (calls (body Checked.machine).eval budget.toNat p) := by
  obtain ⟨c,made⟩ := compiled
  have cap : Image.Fits frame (memory budget p).heap := ⟨rfl,by change 32 ≤ 32; decide⟩
  have credit : (memory budget p).heap.credit = budget.toNat := Nat.sub_zero _
  obtain ⟨u,steps,result,bill⟩ := visit budget.toNat cap credit
  obtain ⟨t,same,run⟩ :=
    (RegionWords.Cmd.execution_iff layout (physical budget p)
      (c := program) (σ := RegionWords.Expr.var) made).mp steps
  subst u
  refine ⟨c,t,made,run,result,?_⟩
  rw [show (memory budget p).heap.spent.toNat = 0 from rfl, Nat.zero_add] at bill
  exact bill

/-- The issued code determines exactly the integer report, including
the receipt for a faulting turn. The only initial data are the four
signed parameters and the unsigned word of credit. -/
theorem correct (budget : Word) (p : Inputs Word) (r : Report (Fin 4) Word) :
    Observed budget p r ↔ r = encodeReport (calls walk budget.toNat (decode p)) := by
  have ok := checked budget p
  rw [← encode_decode p] at ok
  rw [numeric (decode_ok p), encode_decode] at ok
  exact ⟨fun seen => observed_unique seen ok, fun eq => eq.symm ▸ ok⟩

/-- The issued code agrees with the literal equation before the mask
and signed-shift specialization. -/
theorem equation (budget : Word) (p : Inputs Word) :
    Observed budget p (calls (written Checked.reference).eval budget.toNat p) := by
  rw [funext optimized]
  exact checked budget p

end Mettapedia.Machines.TIsa.EquationCompiler.Collatz.Region
