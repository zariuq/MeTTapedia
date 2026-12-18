module

public import Mettapedia.Machines.TIsa.SourceSyntax

/-!
# The structured control of t-ISA

t-ISA's statements are SKIP, one instruction, a sequence, IF, the two bounded
loops, FUND and RETURN. Their meaning is one definition (`execute`) over every
machine state that has registers, an allowance and a receipt (`Machine`), and
it is parametric in the meaning of one instruction. A run either continues
with a state or returns with a status, a payload and the state it stopped in
(`Flow`).

* An instruction step that fails ends the run with its status as payload.
* IF tests a register for 1 or 0; any other word ends the run with
  `invalidInput`.
* A loop reads its bound once, refuses a bound above its cap with
  `unsupported`, counts its index from 0, and, for EARLY_EXIT_LOOP, stops when
  its continuation register is 0 before and after each turn; a continuation
  word that is neither 0 nor 1 is `invalidInput`.
* FUND pays its units from the allowance into the receipt, or ends the run
  with `exhausted` and the receipt unchanged when the remaining allowance is
  smaller.

A map between machine states that keeps registers, allowance and receipt and
commutes with the instruction steps commutes with every run (`execute_map`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Structured

open SourceSyntax

universe u v w x y

/-- What structured control reads and writes of a machine state: its registers, its
allowance and its receipt. -/
structure Machine (σ : Type u) where
  read : σ → Reg → Word
  write : σ → Reg → Word → σ
  budget : σ → Word
  spent : σ → Word
  setSpent : σ → Word → σ

/-- How a statement ends: it continues, or the program returns. -/
inductive Flow (σ : Type u) where
  | continuing (state : σ)
  | returned (status : ExitStatus) (payload : Word) (state : σ)

variable {σ : Type u} {τ : Type w}

namespace Flow

def after : Flow σ → σ
  | .continuing state | .returned _ _ state => state

def thenContinue (first : Flow σ) (next : σ → Flow σ) : Flow σ :=
  match first with
  | .continuing state => next state
  | .returned status payload state => .returned status payload state

/-- The flow with its state mapped. -/
def map (f : σ → τ) : Flow σ → Flow τ
  | .continuing state => .continuing (f state)
  | .returned status payload state => .returned status payload (f state)

end Flow

def fail (status : ExitStatus) (state : σ) : Flow σ := .returned status status.word state

/-- FUND: pay `units` into the receipt, or end the run with `exhausted`. -/
def fund (M : Machine σ) (state : σ) (units : BitVec 32) : Flow σ :=
  let debit := units.zeroExtend 64
  if M.budget state - M.spent state < debit then fail .exhausted state
  else .continuing (M.setSpent state (M.spent state + debit))

/-- The continuation test of an EARLY_EXIT_LOOP, and no test for a COUNT_LOOP. -/
def continueLoop (M : Machine σ) (state : σ) (guard : Option Reg) (next : σ → Flow σ) : Flow σ :=
  match guard with
  | none => next state
  | some condition =>
    if M.read state condition = 1 then next state
    else if M.read state condition = 0 then .continuing state
    else fail .invalidInput state

/-- At most `remaining` turns of a loop body, the index advanced after each. -/
def loop (M : Machine σ) (body : σ → Flow σ) (index : Reg) (guard : Option Reg) :
    ℕ → σ → Flow σ
  | 0, state => .continuing state
  | remaining + 1, state =>
    continueLoop M state guard fun start =>
      (body start).thenContinue fun following =>
        continueLoop M following guard fun next =>
          loop M body index guard remaining (M.write next index (M.read next index + 1))

/-- **The meaning of a statement**, given the meaning of one instruction. -/
def execute (M : Machine σ) {E : Type v} {withStore : Bool}
    (step : σ → Instruction E withStore → Except ExitStatus σ) (state : σ) :
    Statement E withStore → Flow σ
  | .skip => .continuing state
  | .instruction code =>
    match step state code with
    | .ok following => .continuing following
    | .error status => fail status state
  | .seq first second =>
    (execute M step state first).thenContinue fun next => execute M step next second
  | .branch condition yes no =>
    if M.read state condition = 1 then execute M step state yes
    else if M.read state condition = 0 then execute M step state no
    else fail .invalidInput state
  | .counted index bound cap body =>
    if cap.toNat < (M.read state bound).toNat then fail .unsupported state
    else loop M (fun next => execute M step next body) index none
      (M.read state bound).toNat (M.write state index 0)
  | .early index bound continuation cap body =>
    if cap.toNat < (M.read state bound).toNat then fail .unsupported state
    else loop M (fun next => execute M step next body) index (some continuation)
      (M.read state bound).toNat (M.write state index 0)
  | .fund units => fund M state units
  | .ret outcome result => .returned outcome (M.read state result) state

/-! ## Maps between machines -/

/-- A map of states that keeps the registers, the allowance and the receipt, and commutes
with register writes and with paying. -/
structure Morphism (M : Machine σ) (N : Machine τ) (f : σ → τ) : Prop where
  read : ∀ state register, N.read (f state) register = M.read state register
  write : ∀ state register value, N.write (f state) register value = f (M.write state register value)
  budget : ∀ state, N.budget (f state) = M.budget state
  spent : ∀ state, N.spent (f state) = M.spent state
  setSpent : ∀ state value, N.setSpent (f state) value = f (M.setSpent state value)

variable {M : Machine σ} {N : Machine τ} {f : σ → τ}

theorem Flow.map_thenContinue (first : Flow σ) (next : σ → Flow σ) (next' : τ → Flow τ)
    (agree : ∀ state, next' (f state) = (next state).map f) :
    (first.map f).thenContinue next' = (first.thenContinue next).map f := by
  cases first with
  | continuing state => exact agree state
  | returned => rfl

theorem fund_map (morphism : Morphism M N f) (state : σ) (units : BitVec 32) :
    fund N (f state) units = (fund M state units).map f := by
  simp only [fund, morphism.budget, morphism.spent, morphism.setSpent]
  split <;> rfl

theorem continueLoop_map (morphism : Morphism M N f) (state : σ) (guard : Option Reg)
    (next : σ → Flow σ) (next' : τ → Flow τ) (agree : ∀ state, next' (f state) = (next state).map f) :
    continueLoop N (f state) guard next' = (continueLoop M state guard next).map f := by
  cases guard with
  | none => exact agree state
  | some condition =>
    simp only [continueLoop, morphism.read]
    split_ifs <;> first | exact agree state | rfl

theorem loop_map (morphism : Morphism M N f) (body : σ → Flow σ) (body' : τ → Flow τ)
    (agree : ∀ state, body' (f state) = (body state).map f) (index : Reg) (guard : Option Reg) :
    ∀ (remaining : ℕ) (state : σ),
      loop N body' index guard remaining (f state) = (loop M body index guard remaining state).map f
  | 0, _ => rfl
  | remaining + 1, state => by
    simp only [loop]
    apply continueLoop_map morphism
    intro started
    rw [agree]
    apply Flow.map_thenContinue
    intro following
    apply continueLoop_map morphism
    intro latched
    rw [morphism.read, morphism.write]
    exact loop_map morphism body body' agree index guard remaining _

/-- **Runs commute with maps of machines.** A map of states that is a morphism of the
machines and commutes with the instruction steps, through a translation of instructions,
commutes with the runs of every statement and its translation. -/
theorem execute_map (morphism : Morphism M N f) {E : Type x} {E' : Type y} {w w' : Bool}
    (step : σ → Instruction E w → Except ExitStatus σ) (step' : τ → Instruction E' w' → Except ExitStatus τ)
    (translate : Statement E w → Statement E' w')
    (skip : translate .skip = .skip)
    (instruction : ∀ code, ∃ code', translate (.instruction code) = .instruction code' ∧
      ∀ state, step' (f state) code' = (step state code).map f)
    (seq : ∀ first second, translate (.seq first second) = .seq (translate first) (translate second))
    (branch : ∀ condition yes no,
      translate (.branch condition yes no) = .branch condition (translate yes) (translate no))
    (counted : ∀ index bound cap body,
      translate (.counted index bound cap body) = .counted index bound cap (translate body))
    (early : ∀ index bound continuation cap body,
      translate (.early index bound continuation cap body) =
        .early index bound continuation cap (translate body))
    (fundPoint : ∀ units, translate (.fund units) = .fund units)
    (ret : ∀ outcome result, translate (.ret outcome result) = .ret outcome result) :
    ∀ (statement : Statement E w) (state : σ),
      execute N step' (f state) (translate statement) = (execute M step state statement).map f
  | .skip, _ => by rw [skip]; rfl
  | .instruction code, state => by
    obtain ⟨code', translated, steps⟩ := instruction code
    rw [translated]
    simp only [execute, steps]
    cases step state code <;> rfl
  | .seq first second, state => by
    rw [seq]
    simp only [execute]
    rw [execute_map morphism step step' translate skip instruction seq branch counted early fundPoint ret
      first state]
    apply Flow.map_thenContinue
    intro next
    exact execute_map morphism step step' translate skip instruction seq branch counted early fundPoint ret
      second next
  | .branch condition yes no, state => by
    rw [branch]
    simp only [execute, morphism.read]
    split_ifs
    · exact execute_map morphism step step' translate skip instruction seq branch counted early fundPoint ret
        yes state
    · exact execute_map morphism step step' translate skip instruction seq branch counted early fundPoint ret
        no state
    · rfl
  | .counted index bound cap body, state => by
    rw [counted]
    simp only [execute, morphism.read]
    split_ifs
    · rfl
    · rw [morphism.write]
      exact loop_map morphism _ _ (execute_map morphism step step' translate skip instruction seq branch
        counted early fundPoint ret body) index none _ _
  | .early index bound continuation cap body, state => by
    rw [early]
    simp only [execute, morphism.read]
    split_ifs
    · rfl
    · rw [morphism.write]
      exact loop_map morphism _ _ (execute_map morphism step step' translate skip instruction seq branch
        counted early fundPoint ret body) index (some continuation) _ _
  | .fund units, state => by
    rw [fundPoint]
    exact fund_map morphism state units
  | .ret outcome result, state => by
    rw [ret]
    simp only [execute, morphism.read]
    rfl

end Mettapedia.Machines.TIsa.Structured
