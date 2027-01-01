module

public import Mettapedia.Machines.TIsa.EquationCompiler.RegionTurns

/-!
# A paid visit through the region command compiler

The pending parameters on a pause and the result word on success are
in memory. The receipt is exact. The operations supported by the
modular region compiler cover successful checked computations. A
handoff requires a checked target or replay at the preceding pause.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Image

open RegionWords (Store Cmd Run Binding Signal)
open FundedLoop (single)

variable {m n : Nat} {w : Window} {s : Store n} {x : Values}
    {ρ : Layout (Fin m) Place} {b : Body Word (Fin m)}
    {body : Cmd n true} {pause : Cmd n false}

def Known (out : Stop (Fin m) Word) := ∀ p, out ≠ .returnToSource p

def code : Stop (Fin m) Word → Word
  | .answer _ => 0
  | .pause _ => 1
  | .returnToSource _ => 2

def payload (w : Window) (t : Store n) : Stop (Fin m) Word → Prop
  | .answer v => t.heap.get w.view 0 = some v
  | .pause p => ∀ i, t.heap.get w.view (index i.val) = some (p i)
  | .returnToSource _ => False

def visit (body : Cmd n true) (pause : Cmd n false) : Cmd n false :=
  .paid single body pause

def Delivered (w : Window) (c : Cmd n false) (s : Store n) (r : Report (Fin m) Word) :=
  ∃ t, Run Binding.slot c s t (.ret .completed (code r.stop)) ∧
       payload w t r.stop ∧ t.heap.spent.toNat = s.heap.spent.toNat + r.spent

theorem pay_one {k : Nat} (enough : s.heap.credit = k+1) :
    (s.pay single).heap.spent.toNat = s.heap.spent.toNat + 1 ∧
    (s.pay single).heap.credit = k := by
  have room := s.heap.budget.isLt
  have eq : (s.pay single).heap.spent.toNat = s.heap.spent.toNat + 1 := by
    change (s.heap.spent + single.word).toNat = _
    rw [BitVec.toNat_add,Funding.Grade.word_toNat,show single.units.toNat = 1 from rfl]
    unfold RegionWords.Heap.credit at enough
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨eq,?_⟩
  unfold RegionWords.Heap.credit at enough ⊢
  rw [eq,show (s.pay single).heap.budget = s.heap.budget from rfl]
  omega

/-- The compiler uses a single payment at the entry of each turn.
No dynamic path assumption is needed on the untaken branches. -/
theorem region_visit (valid : b.Valid) (translated : Issued w n (b.compile ρ) body)
    (handler : Save w n ρ (List.finRange m) pause)
    (apart : ∀ i j : Fin m, ρ.name i ≠ .frame j.val) (room : m ≤ w.size)
    (k : Nat) (credit : s.heap.credit = k) (start : Represents w x s)
    (known : Known (calls b.eval k (ρ.read x)).stop) :
    Delivered w (visit body pause) s (calls b.eval k (ρ.read x)) := by
  induction k generalizing s x with
  | zero =>
    have short : ¬ single.units.toNat ≤ s.heap.credit := by rw [credit]; decide
    obtain ⟨t,run,each,_,spent⟩ := handler.stored apart room start
    refine ⟨t,.pauseReturn _ short run,?_,?_⟩
    · intro i
      simpa only [List.mem_finRange,↓reduceIte,Layout.read,Function.comp_apply] using each i
    · rw [spent]; rfl
  | succ k ih =>
    obtain ⟨spent,remain⟩ := pay_one credit
    have canPay : single.units.toNat ≤ s.heap.credit := by rw [credit]; exact Nat.succ_pos _
    have paid : Represents w x (s.pay single) :=
      ⟨⟨start.fits.write,start.fits.room⟩,start.regs,start.words⟩
    rw [calls,← Body.turn b valid ρ x] at known ⊢
    have good : (b.compile ρ).run x ≠ .elsewhere := by
      intro failed
      rw [failed] at known
      exact known _ rfl
    obtain ⟨u,signal,turn,effect,budget,charge⟩ := translated.exec paid good
    cases actual : (b.compile ρ).run x with
    | elsewhere => exact (good actual).elim
    | answer v =>
      rw [actual] at effect
      obtain ⟨rfl,answer⟩ := effect
      exact ⟨u,.paidReturn _ canPay turn,answer,by rw [charge,spent]; rfl⟩
    | again y =>
      rw [actual] at effect known
      obtain ⟨rfl,after⟩ := effect
      have left : u.heap.credit = k := by
        rw [RegionWords.Heap.credit,budget,charge]
        exact remain
      obtain ⟨t,rest,result,receipt⟩ := ih left after known
      refine ⟨t,.again canPay turn rest,result,?_⟩
      rw [receipt,charge,spent,Nat.add_assoc]
      rfl

/-- At the public entry, spill contents are arbitrary. A compilation
that succeeded in the existing region compiler can be run on the word
machine, with an explicit readout of both parameters and expenditure. -/
theorem machine {r : Room} {args : Fin m → Word} {slice : Slice m Word}
    {regs : RegionWords.Places n} {free : List SourceSyntax.Reg}
    {program : RegionWords.Code} {machine : WordExecution.State}
    (valid : b.Valid) (placement : slice.room = r)
    (translated : Issued w n (b.compile (r.opened m)) body)
    (handler : Save w n (r.opened m) (List.finRange m) pause)
    (capacity : m ≤ w.size)
    (start : Represents w (slice.start args) s) (grant : s.heap.credit = slice.budget)
    (layout : RegionWords.Layout regs free) (physical : RegionWords.Realizes regs s machine)
    (compiled : (visit body pause).compile (fun i => .var i) regs free = some program)
    (known : Known (calls b.eval slice.budget args).stop) :
    let r := calls b.eval slice.budget args
    ∃ t, RegionWords.Code.run program machine = .returned .completed (code r.stop) t ∧
      payload w (RegionWords.snapshot regs t) r.stop ∧
      t.spent.toNat = machine.spent.toNat + r.spent := by
  subst r
  have apart (i j : Fin m) :=
    (Room.protected_word (Nat.lt_of_lt_of_le j.isLt slice.separate) m).1 i
  have known' := known
  rw [← slice.loads args] at known'
  have delivered := region_visit valid translated handler apart capacity _ grant start known'
  rw [slice.loads] at delivered
  obtain ⟨u,exec,result,receipt⟩ := delivered
  obtain ⟨t,same,run⟩ := (RegionWords.Cmd.execution_iff layout physical compiled).mp exec
  subst u
  exact ⟨t,run,result,by rw [physical.receipt];exact receipt⟩

end Mettapedia.Machines.TIsa.EquationCompiler.Image
