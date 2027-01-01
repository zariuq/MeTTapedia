module

public import Mettapedia.Machines.TIsa.FundedBlocks

/-!
# Direct jumps across a funded loop's leading constant-dispatch chain

When a funded loop's body starts with a chain of 64-bit equality or
inequality comparisons against constants on a single dispatch register,
each arm whose incoming live set excludes the skipped condition
registers can be entered directly once the next turn's dispatch
register is statically known.

The unpaid path still runs the loop's pause block with the updated
dispatch register in place, because the turn settles the dispatch
register before checking remaining credit.

This module proves:
1. `write_self_eq`: rewriting a register to its already-known value is
   the identity on `State` (justifying omitting redundant constant loads
   inside a matched dispatch arm).
2. `chain_select_agree`: evaluating a leading constant-dispatch chain on
   a state with `s.registers dispReg = k` agrees outside the dead
   condition registers with jumping directly to the first matching arm
   (or the default arm when no earlier constant matches).
3. `funded_directEnter_agree` and `funded_directEnter_obsEq`: paying for
   a turn and jumping directly to the selected arm (falling back to
   `pause` when credit is short) has the exact same observable outcome
   (exit status, return value, spent fuel, and memory) as re-entering
   the top of the funded loop.
4. `funded_rewrite_agree`: replacing tail back-edges inside loop bodies
   by direct-jump continuations preserves the multi-turn funded loop's
   observable semantics at every fuel budget.
5. Positive controls (duplicate constants where first wins, negated `Ne`
   tests, default fallthrough, unpaid pause preserving `dispReg`) and
   negative controls (a target reading a skipped condition register, and
   an incomplete lookup table misrouting to `default`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.DirectJump

open SourceSyntax WordExecution

/-! ## Agreement outside dead condition registers -/

/-- Two states agree on all observable machine components and on every
register outside `dead`. -/
structure AgreeOutside (dead : List Reg) (s t : State) : Prop where
  regions : s.regions = t.regions
  frame : s.frame = t.frame
  memory : s.memory = t.memory
  budget : s.budget = t.budget
  spent : s.spent = t.spent
  regs : ∀ r, r ∉ dead → s.registers r = t.registers r

namespace AgreeOutside

theorem refl (dead : List Reg) (s : State) : AgreeOutside dead s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem symm {dead : List Reg} {s t : State} (h : AgreeOutside dead s t) :
    AgreeOutside dead t s :=
  ⟨h.regions.symm, h.frame.symm, h.memory.symm, h.budget.symm, h.spent.symm,
    fun r hr => (h.regs r hr).symm⟩

theorem trans {dead : List Reg} {s t u : State}
    (h1 : AgreeOutside dead s t) (h2 : AgreeOutside dead t u) :
    AgreeOutside dead s u :=
  ⟨h1.regions.trans h2.regions, h1.frame.trans h2.frame, h1.memory.trans h2.memory,
    h1.budget.trans h2.budget, h1.spent.trans h2.spent,
    fun r hr => (h1.regs r hr).trans (h2.regs r hr)⟩

theorem mono {d1 d2 : List Reg} (sub : ∀ r, r ∈ d1 → r ∈ d2) {s t : State}
    (h : AgreeOutside d1 s t) : AgreeOutside d2 s t :=
  ⟨h.regions, h.frame, h.memory, h.budget, h.spent,
    fun r hr => h.regs r (fun h1 => hr (sub r h1))⟩

theorem valid_iff {dead : List Reg} {s t : State} (h : AgreeOutside dead s t) :
    Valid s ↔ Valid t := by
  unfold Valid
  rw [h.spent, h.budget]

theorem credit_eq {dead : List Reg} {s t : State} (h : AgreeOutside dead s t) :
    credit s = credit t := by
  unfold credit
  rw [h.budget, h.spent]

theorem pay_agree {dead : List Reg} {s t : State} (h : AgreeOutside dead s t)
    (u : BitVec 32) : AgreeOutside dead (pay s u) (pay t u) :=
  ⟨h.regions, h.frame, h.memory, h.budget, by simp [pay, h.spent], h.regs⟩

theorem write_dead_left {dead : List Reg} {s : State} {r : Reg} (hr : r ∈ dead) (v : Word) :
    AgreeOutside dead (s.write r v) s :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun q hq => by
    simp only [State.write, Function.update]
    split
    · rename_i eq; subst eq; exact (hq hr).elim
    · rfl⟩

theorem write_agree {dead : List Reg} {s t : State} (h : AgreeOutside dead s t)
    (r : Reg) (v : Word) : AgreeOutside dead (s.write r v) (t.write r v) :=
  ⟨h.regions, h.frame, h.memory, h.budget, h.spent, fun q hq => by
    simp only [State.write, Function.update]
    split
    · rfl
    · exact h.regs q hq⟩

end AgreeOutside

/-- Agreement of `Flow` outcomes outside `dead`. -/
def FlowAgree (dead : List Reg) : Flow → Flow → Prop
  | .continuing s, .continuing t => AgreeOutside dead s t
  | .returned c1 v1 s, .returned c2 v2 t => c1 = c2 ∧ v1 = v2 ∧ AgreeOutside dead s t
  | _, _ => False

namespace FlowAgree

theorem refl (dead : List Reg) : ∀ f, FlowAgree dead f f
  | .continuing s => AgreeOutside.refl dead s
  | .returned _ _ s => ⟨rfl, rfl, AgreeOutside.refl dead s⟩

theorem symm {dead : List Reg} : ∀ {f g}, FlowAgree dead f g → FlowAgree dead g f
  | .continuing _, .continuing _, h => AgreeOutside.symm h
  | .returned _ _ _, .returned _ _ _, ⟨hc, hv, hs⟩ => ⟨hc.symm, hv.symm, AgreeOutside.symm hs⟩

theorem trans {dead : List Reg} : ∀ {f g k}, FlowAgree dead f g → FlowAgree dead g k → FlowAgree dead f k
  | .continuing _, .continuing _, .continuing _, h1, h2 => AgreeOutside.trans h1 h2
  | .returned _ _ _, .returned _ _ _, .returned _ _ _, ⟨c1, v1, s1⟩, ⟨c2, v2, s2⟩ =>
      ⟨c1.trans c2, v1.trans v2, AgreeOutside.trans s1 s2⟩

theorem mono {d1 d2 : List Reg} (sub : ∀ r, r ∈ d1 → r ∈ d2) :
    ∀ {f g}, FlowAgree d1 f g → FlowAgree d2 f g
  | .continuing _, .continuing _, h => AgreeOutside.mono sub h
  | .returned _ _ _, .returned _ _ _, ⟨hc, hv, hs⟩ => ⟨hc, hv, AgreeOutside.mono sub hs⟩

end FlowAgree

/-- Full observable equivalence of two `Flow` results: identical exit status,
return value, spent fuel, budget, memory, frame, and regions. -/
def ObsEq : Flow → Flow → Prop
  | .continuing s, .continuing t =>
      s.regions = t.regions ∧ s.frame = t.frame ∧ s.memory = t.memory ∧
      s.budget = t.budget ∧ s.spent = t.spent
  | .returned c1 v1 s, .returned c2 v2 t =>
      c1 = c2 ∧ v1 = v2 ∧
      s.regions = t.regions ∧ s.frame = t.frame ∧ s.memory = t.memory ∧
      s.budget = t.budget ∧ s.spent = t.spent
  | _, _ => False

theorem FlowAgree.obsEq {dead : List Reg} : ∀ {f g}, FlowAgree dead f g → ObsEq f g
  | .continuing _, .continuing _, h => ⟨h.regions, h.frame, h.memory, h.budget, h.spent⟩
  | .returned _ _ _, .returned _ _ _, ⟨hc, hv, hs⟩ =>
      ⟨hc, hv, hs.regions, hs.frame, hs.memory, hs.budget, hs.spent⟩

/-- A closed `Block` respects dead registers `dead` if states agreeing outside
`dead` produce flows agreeing outside `dead`. -/
def BlockRespects (dead : List Reg) (b : Block) : Prop :=
  ∀ s t, AgreeOutside dead s t → FlowAgree dead (b.run s) (b.run t)

/-- An `OpenBlock` respects dead registers `dead` if plugging any two
continuations that agree on `dead`-equivalent states yields `dead`-agreeing
flows. -/
def OpenRespects (dead : List Reg) (ob : OpenBlock) : Prop :=
  ∀ k1 k2 : Block,
    (∀ s t, AgreeOutside dead s t → FlowAgree dead (k1.run s) (k2.run t)) →
    ∀ s t, AgreeOutside dead s t → FlowAgree dead ((ob.plug k1).run s) ((ob.plug k2).run t)

theorem OpenRespects.plug {dead : List Reg} {ob : OpenBlock} (h : OpenRespects dead ob)
    {k : Block} (hk : BlockRespects dead k) : BlockRespects dead (ob.plug k) :=
  h k k hk

theorem OpenRespects.next (dead : List Reg) : OpenRespects dead OpenBlock.next :=
  fun _ _ hk s t hst => hk s t hst

theorem OpenRespects.leave (dead : List Reg) : OpenRespects dead OpenBlock.leave := by
  intro _ _ _ s t hst
  exact hst

theorem OpenRespects.seq {dead : List Reg} {b : Block} {rest : OpenBlock}
    (hb : BlockRespects dead b) (hr : OpenRespects dead rest) :
    OpenRespects dead (OpenBlock.seq b rest) := by
  intro k1 k2 hk s t hst
  have h1 := hb s t hst
  change FlowAgree dead ((b.run s).thenContinue (rest.plug k1).run)
    ((b.run t).thenContinue (rest.plug k2).run)
  cases hs : b.run s <;> cases ht : b.run t <;> rw [hs, ht] at h1
  · exact hr k1 k2 hk _ _ h1
  · exact False.elim h1
  · exact False.elim h1
  · exact h1

theorem OpenRespects.branch {dead : List Reg} {c : Reg} (hc : c ∉ dead)
    {yes no : OpenBlock} (hy : OpenRespects dead yes) (hn : OpenRespects dead no) :
    OpenRespects dead (OpenBlock.branch c yes no) := by
  intro k1 k2 hk s t hst
  have hreg : s.registers c = t.registers c := hst.regs c hc
  change FlowAgree dead ((Block.branch c (yes.plug k1) (no.plug k1)).run s)
    ((Block.branch c (yes.plug k2) (no.plug k2)).run t)
  simp only [Block.branch, hreg]
  split
  · exact hy k1 k2 hk s t hst
  · split
    · exact hn k1 k2 hk s t hst
    · exact ⟨rfl, rfl, hst⟩

/-! ## Redundant constant load elimination -/

/-- Writing a register to the value it already holds leaves the entire machine
state unchanged. -/
theorem write_self_eq (s : State) (r : Reg) (k : Word) (h : s.registers r = k) :
    s.write r k = s := by
  cases s with
  | mk regs rg fr mem bud sp =>
    simp only [State.write] at h ⊢
    congr 1
    funext q
    simp only [Function.update]
    split
    · rename_i eq; subst eq; exact h.symm
    · rfl

/-- Executing a 64-bit immediate load of `k` into `r` is a no-op whenever `r`
already holds `k`. -/
theorem imm_redundant_of_eq (s : State) (r : Reg) (k : Word) (h : s.registers r = k) :
    (Block.ofStmt (.instruction (.immediate .u64 r k))).run s = .continuing s := by
  change execute s (.instruction (.immediate .u64 r k)) = .continuing s
  rw [execute_instruction]
  simp [instruction, scalarInstruction, Instruction.destination?, Instruction.reads,
    ScalarInstructions.evaluate, ScalarInstructions.normalize, write_self_eq s r k h]

/-! ## Leading constant-dispatch chains -/

/-- 64-bit equality or inequality comparison of `disp` against immediate `k`,
storing the Boolean result (`0` or `1`) in `cond`. -/
def cmpImm (negated : Bool) (cond disp : Reg) (k : Word) : Block where
  run s :=
    let hit := if negated then s.registers disp != k else s.registers disp == k
    .continuing (s.write cond (if hit then 1 else 0))
  paid _ h := ⟨rfl, le_rfl, h⟩

/-- One step of a leading constant-dispatch chain on `dispReg`. -/
structure DispatchStep where
  cond : Reg
  key : Word
  negated : Bool
  target : OpenBlock

/-- A leading constant-dispatch chain at the top of a funded loop's body. -/
structure DispatchChain where
  dispReg : Reg
  steps : List DispatchStep
  defaultBranch : OpenBlock

namespace DispatchChain

def conds (c : DispatchChain) : List Reg :=
  c.steps.map (·.cond)

def toOpenBlockSteps (disp : Reg) (defB : OpenBlock) : List DispatchStep → OpenBlock
  | [] => defB
  | st :: rest =>
      let tail := toOpenBlockSteps disp defB rest
      OpenBlock.seq (cmpImm st.negated st.cond disp st.key)
        (if st.negated then OpenBlock.branch st.cond tail st.target
         else OpenBlock.branch st.cond st.target tail)

/-- The loop body formed by evaluating each comparison and branch in order. -/
def toOpenBlock (c : DispatchChain) : OpenBlock :=
  toOpenBlockSteps c.dispReg c.defaultBranch c.steps

def selectSteps (defB : OpenBlock) : List DispatchStep → Word → OpenBlock
  | [], _ => defB
  | st :: rest, k =>
      if k = st.key then st.target else selectSteps defB rest k

/-- Direct target selection for a known value `k` of `dispReg`: the first
matching key wins, falling back to `defaultBranch` if none matches. -/
def select (c : DispatchChain) (k : Word) : OpenBlock :=
  selectSteps c.defaultBranch c.steps k

/-- Side conditions matching `scan_dispatch` in `tisa_code.c`:
1. No comparison writes to `dispReg`.
2. Every target arm and the default arm respect the dead condition registers. -/
structure WellFormed (dead : List Reg) (c : DispatchChain) : Prop where
  conds_sub : ∀ r, r ∈ c.conds → r ∈ dead
  disp_live : c.dispReg ∉ dead
  targets_respect : ∀ st ∈ c.steps, OpenRespects dead st.target
  default_respect : OpenRespects dead c.defaultBranch

theorem WellFormed.tail {dead : List Reg} {disp : Reg} {st : DispatchStep}
    {rest : List DispatchStep} {defB : OpenBlock}
    (wf : WellFormed dead ⟨disp, st :: rest, defB⟩) :
    WellFormed dead ⟨disp, rest, defB⟩ where
  conds_sub r hr := wf.conds_sub r (by simp [conds] at hr ⊢; exact Or.inr hr)
  disp_live := wf.disp_live
  targets_respect s hs := wf.targets_respect s (List.mem_cons_of_mem _ hs)
  default_respect := wf.default_respect

theorem WellFormed.select_respect {dead : List Reg} {c : DispatchChain}
    (wf : WellFormed dead c) (k : Word) : OpenRespects dead (c.select k) := by
  cases c with
  | mk disp steps defB =>
    induction steps with
    | nil => exact wf.default_respect
    | cons st rest ih =>
      simp only [select, selectSteps]
      split
      · exact wf.targets_respect st List.mem_cons_self
      · exact ih wf.tail

/-- Evaluating the full dispatch chain on a state whose dispatch register holds
`k` agrees outside `dead` with jumping straight to `c.select k`. -/
theorem chain_select_agree {dead : List Reg} (c : DispatchChain) (wf : c.WellFormed dead)
    (k : Word) (k1 k2 : Block)
    (hk : ∀ s t, AgreeOutside dead s t → FlowAgree dead (k1.run s) (k2.run t)) :
    ∀ s t, AgreeOutside dead s t → s.registers c.dispReg = k →
      FlowAgree dead ((c.toOpenBlock.plug k1).run s) (((c.select k).plug k2).run t) := by
  cases c with
  | mk disp steps defB =>
    induction steps with
    | nil =>
      intro s t hst _
      exact wf.default_respect k1 k2 hk s t hst
    | cons st rest ih =>
      intro s t hst hdisp
      have hcond : st.cond ∈ dead := wf.conds_sub st.cond (by simp [conds])
      have hstep : AgreeOutside dead (s.write st.cond (if (if st.negated then s.registers disp != st.key else s.registers disp == st.key) then 1 else 0)) t :=
        (AgreeOutside.write_dead_left hcond _).trans hst
      have hdisp_after : (s.write st.cond (if (if st.negated then s.registers disp != st.key else s.registers disp == st.key) then 1 else 0)).registers disp = k := by
        simp only [State.write, Function.update]
        split
        · rename_i eq; exact (wf.disp_live (eq ▸ hcond)).elim
        · exact hdisp
      simp only [toOpenBlock, toOpenBlockSteps, select, selectSteps, OpenBlock.seq, Block.seq, cmpImm,
        Structured.Flow.thenContinue]
      by_cases hmatch : k = st.key
      · subst hmatch
        cases hneg : st.negated
        · simp only [Bool.false_eq_true, ↓reduceIte, hdisp, beq_self_eq_true, OpenBlock.branch,
            Block.branch, State.write, Function.update_self]
          exact wf.targets_respect st List.mem_cons_self k1 k2 hk _ t (by
            simpa [State.write, hneg, hdisp] using hstep)
        · simp only [↓reduceIte, hdisp, bne_self_eq_false, Bool.false_eq_true, OpenBlock.branch,
            Block.branch, State.write, Function.update_self]
          have h01 : ((0 : Word) = 1) = False := by decide
          simp only [h01, ↓reduceIte]
          exact wf.targets_respect st List.mem_cons_self k1 k2 hk _ t (by
            simpa [State.write, hneg, hdisp] using hstep)
      · have hbeq : (s.registers disp == st.key) = false := by
          rw [hdisp]; exact beq_false_of_ne hmatch
        have hbne : (s.registers disp != st.key) = true := by
          rw [hdisp]; exact bne_iff_ne.mpr hmatch
        cases hneg : st.negated
        · simp only [Bool.false_eq_true, ↓reduceIte, hbeq, hmatch, OpenBlock.branch,
            Block.branch, State.write, Function.update_self]
          have h01 : ((0 : Word) = 1) = False := by decide
          simp only [h01, ↓reduceIte]
          exact ih wf.tail _ t (by simpa [State.write, hneg, hbeq] using hstep)
            (by simpa [State.write, hneg, hbeq] using hdisp_after)
        · simp only [↓reduceIte, hbne, hmatch, OpenBlock.branch,
            Block.branch, State.write, Function.update_self]
          exact ih wf.tail _ t (by simpa [State.write, hneg, hbne] using hstep)
            (by simpa [State.write, hneg, hbne] using hdisp_after)

/-- A well-formed dispatch chain itself respects `dead`. -/
theorem toOpenBlock_respects {dead : List Reg} (c : DispatchChain) (wf : c.WellFormed dead) :
    OpenRespects dead c.toOpenBlock := by
  cases c with
  | mk disp steps defB =>
    induction steps with
    | nil => exact wf.default_respect
    | cons st rest ih =>
      intro k1 k2 hk s t hst
      have hdisp : s.registers disp = t.registers disp := hst.regs disp wf.disp_live
      let hit : Bool := if st.negated then s.registers disp != st.key else s.registers disp == st.key
      let v : Word := if hit then 1 else 0
      have hst' : AgreeOutside dead (s.write st.cond v) (t.write st.cond v) :=
        hst.write_agree st.cond v
      simp only [toOpenBlock, toOpenBlockSteps, OpenBlock.seq, Block.seq, cmpImm,
        Structured.Flow.thenContinue]
      have hv : (if (if st.negated then t.registers disp != st.key else t.registers disp == st.key) then (1 : Word) else 0) = v := by
        simp only [v, hit, hdisp]
      have hvs : (if (if st.negated then s.registers disp != st.key else s.registers disp == st.key) then (1 : Word) else 0) = v := rfl
      rw [hv, hvs]
      cases hneg : st.negated
      · simp only [Bool.false_eq_true, ↓reduceIte, OpenBlock.branch, Block.branch,
          State.write, Function.update_self]
        cases hhit : hit
        · have h01 : ((0 : Word) = 1) = False := by decide
          simp only [v, hhit, Bool.false_eq_true, ↓reduceIte, h01]
          exact ih wf.tail k1 k2 hk _ _ (by simpa [State.write, v, hhit] using hst')
        · simp only [v, hhit, ↓reduceIte]
          exact wf.targets_respect st List.mem_cons_self k1 k2 hk _ _ (by simpa [State.write, v, hhit] using hst')
      · simp only [↓reduceIte, OpenBlock.branch, Block.branch, State.write, Function.update_self]
        cases hhit : hit
        · have h01 : ((0 : Word) = 1) = False := by decide
          simp only [v, hhit, Bool.false_eq_true, ↓reduceIte, h01]
          exact wf.targets_respect st List.mem_cons_self k1 k2 hk _ _ (by simpa [State.write, v, hhit] using hst')
        · simp only [v, hhit, ↓reduceIte]
          exact ih wf.tail k1 k2 hk _ _ (by simpa [State.write, v, hhit] using hst')

end DispatchChain

/-! ## Funded loops with direct jumps -/

/-- The `OpenBlock.funded` loop preserves agreement outside `dead` whenever its
body and pause block respect `dead`. -/
theorem funded_respects {dead : List Reg} (d : Funding.Grade)
    (body : OpenBlock) (pause : Block)
    (hbody : OpenRespects dead body) (hpause : BlockRespects dead pause) :
    BlockRespects dead (OpenBlock.funded d body pause) := by
  intro s t hst
  have hiter : ∀ n s t, AgreeOutside dead s t →
      FlowAgree dead ((OpenBlock.iterate d body pause n).run s)
        ((OpenBlock.iterate d body pause n).run t) := by
    intro n
    induction n with
    | zero => exact hpause
    | succ n ih =>
      intro s t hst
      simp only [OpenBlock.iterate, OpenBlock.enter, hst.credit_eq]
      split
      · exact hbody _ _ ih _ _ (hst.pay_agree d.units)
      · exact hpause s t hst
  change FlowAgree dead
    ((OpenBlock.iterate d body pause (credit s / d.units.toNat)).run s)
    ((OpenBlock.iterate d body pause (credit t / d.units.toNat)).run t)
  rw [hst.credit_eq]
  exact hiter _ s t hst

/-- Paying for the next turn and jumping directly to `c.select k` (falling back
to `pause` when credit is short, with `s` including `s.registers c.dispReg = k`
preserved intact). -/
def directEnter (d : Funding.Grade) (c : DispatchChain) (pause : Block) (k : Word) : Block where
  run s :=
    if d.units.toNat ≤ credit s then
      ((c.select k).plug (OpenBlock.funded d c.toOpenBlock pause)).run (pay s d.units)
    else pause.run s
  paid s h := by
    split
    · rename_i fits
      have p := (charged _ fits h).1
      exact p.trans (((c.select k).plug (OpenBlock.funded d c.toOpenBlock pause)).paid _ p.valid)
    · exact pause.paid s h

/-- Direct-jump soundness for a single turn (and its full continuation):
paying and jumping directly to `c.select k` agrees outside `dead` with entering
the top of the funded loop, for every valid state with `s.registers c.dispReg = k`
and every fuel budget (including unpaid pauses). -/
theorem funded_directEnter_agree {dead : List Reg} (d : Funding.Grade)
    (c : DispatchChain) (pause : Block) (wf : c.WellFormed dead)
    (hpause : BlockRespects dead pause) (k : Word)
    (s : State) (hvalid : Valid s) (hdisp : s.registers c.dispReg = k) :
    FlowAgree dead
      ((OpenBlock.funded d c.toOpenBlock pause).run s)
      ((directEnter d c pause k).run s) := by
  rw [OpenBlock.step d c.toOpenBlock pause s hvalid]
  simp only [directEnter]
  split
  · have hloop : BlockRespects dead (OpenBlock.funded d c.toOpenBlock pause) :=
      funded_respects d c.toOpenBlock pause (c.toOpenBlock_respects wf) hpause
    exact c.chain_select_agree wf k _ _ hloop (pay s d.units) (pay s d.units)
      (AgreeOutside.refl dead _) hdisp
  · exact FlowAgree.refl dead (pause.run s)

theorem funded_directEnter_obsEq {dead : List Reg} (d : Funding.Grade)
    (c : DispatchChain) (pause : Block) (wf : c.WellFormed dead)
    (hpause : BlockRespects dead pause) (k : Word)
    (s : State) (hvalid : Valid s) (hdisp : s.registers c.dispReg = k) :
    ObsEq
      ((OpenBlock.funded d c.toOpenBlock pause).run s)
      ((directEnter d c pause k).run s) :=
  (funded_directEnter_agree d c pause wf hpause k s hvalid hdisp).obsEq

/-- Multi-turn loop soundness: replacing a funded loop's body `body1` by an
optimized body `body2` (e.g. with tail `next` edges redirected to `directEnter`
or redundant constant loads eliminated) preserves `FlowAgree dead` and `ObsEq`
for every valid starting state and every fuel budget, provided each paid single
turn agrees when continuations agree. -/
theorem funded_body_equiv {dead : List Reg} (d : Funding.Grade)
    (body1 body2 : OpenBlock) (pause : Block)
    (hpause : BlockRespects dead pause)
    (hturn : ∀ k1 k2 : Block,
      (∀ s t, Valid s → Valid t → AgreeOutside dead s t → FlowAgree dead (k1.run s) (k2.run t)) →
      ∀ s t, Valid s → Valid t → AgreeOutside dead s t →
        FlowAgree dead ((body1.plug k1).run s) ((body2.plug k2).run t)) :
    ∀ s t, Valid s → Valid t → AgreeOutside dead s t →
      FlowAgree dead
        ((OpenBlock.funded d body1 pause).run s)
        ((OpenBlock.funded d body2 pause).run t) := by
  have hiter : ∀ n s t, Valid s → Valid t → AgreeOutside dead s t →
      FlowAgree dead
        ((OpenBlock.iterate d body1 pause n).run s)
        ((OpenBlock.iterate d body2 pause n).run t) := by
    intro n
    induction n with
    | zero => intro s t _ _ hst; exact hpause s t hst
    | succ n ih =>
      intro s t hs ht hst
      simp only [OpenBlock.iterate, OpenBlock.enter, hst.credit_eq]
      split
      · rename_i fits
        have hs' : Valid (pay s d.units) := (charged _ (by rw [hst.credit_eq]; exact fits) hs).1.valid
        have ht' : Valid (pay t d.units) := (charged _ fits ht).1.valid
        exact hturn _ _ ih _ _ hs' ht' (hst.pay_agree d.units)
      · exact hpause s t hst
  intro s t hs ht hst
  change FlowAgree dead
    ((OpenBlock.iterate d body1 pause (credit s / d.units.toNat)).run s)
    ((OpenBlock.iterate d body2 pause (credit t / d.units.toNat)).run t)
  rw [hst.credit_eq]
  exact hiter _ s t hs ht hst

/-- A tail jump that writes `dispReg := k` and then re-enters via `directEnter`
(avoiding the dispatch chain) agrees with writing `dispReg := k` and returning
via `OpenBlock.next`. -/
def setAndNext (r : Reg) (k : Word) : OpenBlock :=
  OpenBlock.seq (Block.ofStmt (.instruction (.immediate .u64 r k))) OpenBlock.next

def setAndDirect (d : Funding.Grade) (c : DispatchChain) (pause : Block) (k : Word) : OpenBlock where
  plug _ := (Block.ofStmt (.instruction (.immediate .u64 c.dispReg k))).seq
    (directEnter d c pause k)
  local_to _ _ _ _ _ := rfl

theorem setAndNext_equiv_setAndDirect {dead : List Reg} (d : Funding.Grade)
    (c : DispatchChain) (pause : Block) (wf : c.WellFormed dead)
    (hpause : BlockRespects dead pause) (k : Word)
    (s : State) (hs : Valid s) :
    FlowAgree dead
      (((setAndNext c.dispReg k).plug (OpenBlock.funded d c.toOpenBlock pause)).run s)
      (((setAndDirect d c pause k).plug (OpenBlock.funded d c.toOpenBlock pause)).run s) := by
  have hstep : (Block.ofStmt (.instruction (.immediate .u64 c.dispReg k))).run s =
      .continuing (s.write c.dispReg k) := by
    change execute s (.instruction (.immediate .u64 c.dispReg k)) = .continuing (s.write c.dispReg k)
    rw [execute_instruction]
    simp [instruction, scalarInstruction, Instruction.destination?, Instruction.reads,
      ScalarInstructions.evaluate, ScalarInstructions.normalize]
  change FlowAgree dead
    (((Block.ofStmt (.instruction (.immediate .u64 c.dispReg k))).run s).thenContinue
      (OpenBlock.funded d c.toOpenBlock pause).run)
    (((Block.ofStmt (.instruction (.immediate .u64 c.dispReg k))).run s).thenContinue
      (directEnter d c pause k).run)
  rw [hstep]
  exact funded_directEnter_agree d c pause wf hpause k (s.write c.dispReg k) hs
    (by simp [State.write])

/-! ## Positive and negative controls -/

namespace Controls

def regDisp : Reg := ⟨1, by decide⟩
def regAcc  : Reg := ⟨2, by decide⟩
def regCond : Reg := ⟨5, by decide⟩

def emptyState (dispVal accVal budgetVal : Word) : State where
  registers := Function.update (Function.update (fun _ => 0) regDisp dispVal) regAcc accVal
  regions := fun _ => ⟨0, 0, .absent⟩
  frame := fun _ => 0
  memory := fun _ => none
  budget := budgetVal
  spent := 0

def retReg (r : Reg) : OpenBlock where
  plug _ :=
    { run := fun s => .returned .completed (s.registers r) s
      paid := fun _ h => Paid.refl h }
  local_to _ _ _ _ _ := rfl

def retConst (v : Word) : OpenBlock where
  plug _ :=
    { run := fun s => .returned .completed v s
      paid := fun _ h => Paid.refl h }
  local_to _ _ _ _ _ := rfl

def pauseReturnsDisp : Block where
  run s := .returned .completed (s.registers regDisp) s
  paid _ h := Paid.refl h

def sampleChain : DispatchChain where
  dispReg := regDisp
  steps := [
    ⟨regCond, 0, false, retConst 10⟩,   -- K = 0 (Eq): returns 10
    ⟨regCond, 0, false, retConst 999⟩,  -- duplicate K = 0: must be shadowed!
    ⟨regCond, 1, true,  retConst 20⟩    -- K = 1 (Ne-inverted): returns 20
  ]
  defaultBranch := retConst 30

theorem sampleChain_wf : sampleChain.WellFormed [regCond] where
  conds_sub r hr := by simp [DispatchChain.conds, sampleChain] at hr; simp [hr]
  disp_live := by decide
  targets_respect st hst := by
    simp only [sampleChain, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl <;> exact fun _ _ _ _ _ h => ⟨rfl, rfl, h⟩
  default_respect := fun _ _ _ _ _ h => ⟨rfl, rfl, h⟩

theorem pauseReturnsDisp_respects : BlockRespects [regCond] pauseReturnsDisp := by
  intro s t hst
  exact ⟨rfl, hst.regs regDisp (by decide), hst⟩

/-- Positive control 1: duplicate `K = 0` selects the first arm (`10`), `Ne`-inverted
`K = 1` selects `20`, unlisted `K = 7` selects default `30`, and budget `0` runs
`pause` observing `dispReg = K`. -/
theorem positive_dispatch_controls :
    ObsEq ((OpenBlock.funded single sampleChain.toOpenBlock pauseReturnsDisp).run (emptyState 0 0 1))
          ((directEnter single sampleChain pauseReturnsDisp 0).run (emptyState 0 0 1)) ∧
    ObsEq ((OpenBlock.funded single sampleChain.toOpenBlock pauseReturnsDisp).run (emptyState 1 0 1))
          ((directEnter single sampleChain pauseReturnsDisp 1).run (emptyState 1 0 1)) ∧
    ObsEq ((OpenBlock.funded single sampleChain.toOpenBlock pauseReturnsDisp).run (emptyState 7 0 1))
          ((directEnter single sampleChain pauseReturnsDisp 7).run (emptyState 7 0 1)) ∧
    ObsEq ((OpenBlock.funded single sampleChain.toOpenBlock pauseReturnsDisp).run (emptyState 7 0 0))
          ((directEnter single sampleChain pauseReturnsDisp 7).run (emptyState 7 0 0)) := by
  have hvalid (d b : Word) : Valid (emptyState d 0 b) := by
    simp [Valid, emptyState]
  have hdisp (d b : Word) : (emptyState d 0 b).registers regDisp = d := by
    simp [emptyState, regDisp, regAcc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact funded_directEnter_obsEq single sampleChain pauseReturnsDisp sampleChain_wf
      pauseReturnsDisp_respects 0 _ (hvalid 0 1) (hdisp 0 1)
  · exact funded_directEnter_obsEq single sampleChain pauseReturnsDisp sampleChain_wf
      pauseReturnsDisp_respects 1 _ (hvalid 1 1) (hdisp 1 1)
  · exact funded_directEnter_obsEq single sampleChain pauseReturnsDisp sampleChain_wf
      pauseReturnsDisp_respects 7 _ (hvalid 7 1) (hdisp 7 1)
  · exact funded_directEnter_obsEq single sampleChain pauseReturnsDisp sampleChain_wf
      pauseReturnsDisp_respects 7 _ (hvalid 7 0) (hdisp 7 0)

/-- Negative control 1: if target `B_0` reads `regCond` (violating `OpenRespects`),
entering `B_0` directly without running `cmpImm` returns `0` instead of `1`. -/
theorem negative_cond_read_breaks_directJump :
    let badChain : DispatchChain :=
      ⟨regDisp, [⟨regCond, 0, false, retReg regCond⟩], retConst 30⟩
    ¬ ObsEq
        ((OpenBlock.funded single badChain.toOpenBlock pauseReturnsDisp).run (emptyState 0 0 1))
        ((directEnter single badChain pauseReturnsDisp 0).run (emptyState 0 0 1)) := by
  intro badChain h
  have hfit : single.units.toNat ≤ credit (emptyState 0 0 1) := by decide
  have h1 : (OpenBlock.funded single badChain.toOpenBlock pauseReturnsDisp).run (emptyState 0 0 1) =
      .returned .completed 1 ((pay (emptyState 0 0 1) single.units).write regCond 1) := by
    rw [OpenBlock.step single badChain.toOpenBlock pauseReturnsDisp (emptyState 0 0 1)
      (by simp [Valid, emptyState]), ite_eq_left hfit]
    simp [badChain, DispatchChain.toOpenBlock, DispatchChain.toOpenBlockSteps,
      OpenBlock.seq, Block.seq, cmpImm, OpenBlock.branch, Block.branch, retReg,
      State.write, emptyState, pay, regDisp, regAcc, regCond, Structured.Flow.thenContinue]
  have h2 : (directEnter single badChain pauseReturnsDisp 0).run (emptyState 0 0 1) =
      .returned .completed 0 (pay (emptyState 0 0 1) single.units) := by
    dsimp only [directEnter]
    rw [ite_eq_left hfit]
    simp [badChain, DispatchChain.select, DispatchChain.selectSteps,
      retReg, emptyState, pay, regDisp, regAcc, regCond]
  rw [h1, h2] at h
  have hval : (1 : Word) = 0 := h.2.1
  exact (by decide : (1 : Word) ≠ 0) hval

/-- Negative control 2: an incomplete table that drops `K = 0` while still
registering `default` misroutes `K = 0` to `30` instead of `10` (justifying the
`complete` guard before registering `is_default`). -/
theorem negative_incomplete_default_misroutes :
    let fullChain : DispatchChain :=
      ⟨regDisp, [⟨regCond, 0, false, retConst 10⟩], retConst 30⟩
    let incompleteChain : DispatchChain :=
      ⟨regDisp, [], retConst 30⟩
    ¬ ObsEq
        ((OpenBlock.funded single fullChain.toOpenBlock pauseReturnsDisp).run (emptyState 0 0 1))
        ((directEnter single incompleteChain pauseReturnsDisp 0).run (emptyState 0 0 1)) := by
  intro fullChain incompleteChain h
  have hfit : single.units.toNat ≤ credit (emptyState 0 0 1) := by decide
  have h1 : (OpenBlock.funded single fullChain.toOpenBlock pauseReturnsDisp).run (emptyState 0 0 1) =
      .returned .completed 10 ((pay (emptyState 0 0 1) single.units).write regCond 1) := by
    rw [OpenBlock.step single fullChain.toOpenBlock pauseReturnsDisp (emptyState 0 0 1)
      (by simp [Valid, emptyState]), ite_eq_left hfit]
    simp [fullChain, DispatchChain.toOpenBlock, DispatchChain.toOpenBlockSteps,
      OpenBlock.seq, Block.seq, cmpImm, OpenBlock.branch, Block.branch, retConst,
      State.write, emptyState, pay, regDisp, regAcc, regCond, Structured.Flow.thenContinue]
  have h2 : (directEnter single incompleteChain pauseReturnsDisp 0).run (emptyState 0 0 1) =
      .returned .completed 30 (pay (emptyState 0 0 1) single.units) := by
    dsimp only [directEnter]
    rw [ite_eq_left hfit]
    simp [incompleteChain, DispatchChain.select, DispatchChain.selectSteps, retConst]
  rw [h1, h2] at h
  have hval : (10 : Word) = 30 := h.2.1
  exact (by decide : (10 : Word) ≠ 30) hval

end Controls

end Mettapedia.Machines.TIsa.FundedLoop.DirectJump
