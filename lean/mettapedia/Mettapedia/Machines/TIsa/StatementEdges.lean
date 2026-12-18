module

public import Mettapedia.Machines.TIsa.Continuation
public import Mettapedia.Machines.TIsa.Structured

/-!
# A statement is a program of control edges, and a run is a chain of firings

t-ISA's structured control (`Structured.execute`) is compiled to a set of control edges of the
transform calculus (`Control.Edge`: a recipe with a linear control token), and every run of a
statement is a chain of firings of that set's transform system.

**Cells.** A run's cells (`Slot`) are the machine's own cells, through an encoding of its states
(`Encoding`: its registers, allowance and receipt are cells, and writing a register or paying
overwrites exactly those cells), one cell per loop counting the turns left, and the outcome and
the payload of a return. A configuration (`config`) puts the control token of activation 0 at a
point. The edges of a program form a set (`Edges`); a memory instruction may contribute one edge per
address. Their transform system (`system`) has those edges as sites.

**Compilation** (`compile`) gives each statement its edges from an entry point to an exit point:

* an instruction takes its edges from the machine (`Realizes`): a step that continues is one firing
  to the exit, a step that fails one firing to the halt point with the failure as outcome;
* SKIP is a jump; SEQ joins the first statement's exit to the second's entry;
* IF tests its register: `1` to the first branch, `0` to the second, any other word to the halt with
  `invalidInput`;
* a loop's entry reads its bound once: above the cap to the halt with `unsupported`, otherwise the
  index becomes `0` and the loop's cell the bound; its header leaves when no turn is left, or, for
  EARLY_EXIT_LOOP, when the continuation is `0` (any word but `0` and `1` halts with
  `invalidInput`), and otherwise enters the body; its latch, after the body, advances the index and
  counts one turn down, checking the continuation first for EARLY_EXIT_LOOP;
* FUND pays into the receipt, or halts with `exhausted` when the remaining allowance is smaller;
* RETURN halts with its outcome and its register as payload.

**The theorem** (`run_is_chain`): from the configuration at the entry point with a state's cells, a
run that continues is a chain of firings to the configuration at the exit point with the final
state's cells, and a run that returns is a chain of firings to the halt point with the final state's
cells and the return's outcome and payload. The turns-left cells of loops numbered before the
statement's own are kept.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StatementEdges

open SourceSyntax Cells CellEffects Control
open Mettapedia.GSLT.Causality.ResourceInteraction (System)

universe u v w

/-! ## Cells, edges and their transform system -/

/-- The cells of a run under structured control: the machine's own cells, the turns left of each
loop, and the outcome and the payload of a return. -/
inductive Slot (Key : Type u) where
  | cell (key : Key)
  | remaining (loop : ℕ)
  | outcome
  | payload
  deriving DecidableEq

variable {Key : Type u} [DecidableEq Key]

/-- A set of control edges. -/
abbrev Edges (Key : Type u) := Edge (Slot Key) → Prop

/-- The edges of either set. -/
def Edges.union (left right : Edges Key) : Edges Key := fun edge => left edge ∨ right edge

/-- **The transform system of a set of edges**: its sites are the edges of the set, an instance of
an edge is an invocation of its recipe. -/
def system (edges : Edges Key) : System.{u, u} (Cell (Location (Slot Key))) where
  Site := {edge : Edge (Slot Key) // edges edge}
  Instance := fun edge => Invocation edge.val.recipe
  consume := fun {edge} invocation => encode edge.val.recipe.writes invocation.before
  read := fun {edge} invocation => encode edge.val.recipe.reads invocation.before
  produce := fun {edge} invocation => encode edge.val.recipe.writes invocation.after

/-- **An edge of the set fires** from a configuration whose words its guard accepts with some
outputs: the system rewrites the configuration to the edge's finish. -/
theorem fires {edges : Edges Key} {edge : Edge (Slot Key)} (member : edges edge)
    (keys : Finset (Location (Slot Key))) (before after : Location (Slot Key) → Word)
    (included : edge.recipe.support ⊆ keys)
    (guarded : edge.recipe.guard (edge.recipe.inputs.map before) (edge.recipe.outputs.map after) = true) :
    (system edges).theory.rewrites (encode keys before) (encode keys (edge.finish before after)) := by
  let invocation : Invocation edge.recipe := ⟨before, after, guarded⟩
  have enabled : CellEffects.system.Enables (encode keys before) invocation :=
    (enabled_iff edge.recipe invocation keys before).mpr ⟨included, fun _ _ => rfl⟩
  refine ⟨⟨edge, member⟩, invocation, enabled, ?_⟩
  have fired := fire_refines_overwrite edge.recipe invocation keys before enabled
  rw [edge.overwrite_eq before after ((edge.guard_iff before after).mp guarded).2.1] at fired
  exact fired.symm

/-- Firings of a set are firings of every larger set. -/
theorem rewrites_mono {small large : Edges Key} (sub : ∀ edge, small edge → large edge)
    {before after : Multiset (Cell (Location (Slot Key)))}
    (step : (system small).theory.rewrites before after) : (system large).theory.rewrites before after := by
  obtain ⟨⟨edge, member⟩, invocation, enabled, rfl⟩ := step
  exact ⟨⟨edge, sub edge member⟩, invocation, enabled, rfl⟩

/-- Every edge of the set has its cells among `keys`. -/
def Inside (edges : Edges Key) (keys : Finset (Location (Slot Key))) : Prop :=
  ∀ edge, edges edge → edge.recipe.support ⊆ keys

/-- A chain of firings of a set of edges, between configurations encoded on `keys`. -/
def Chain (edges : Edges Key) (keys : Finset (Location (Slot Key)))
    (before after : Location (Slot Key) → Word) : Prop :=
  Relation.ReflTransGen (system edges).theory.rewrites (encode keys before) (encode keys after)

theorem Chain.mono {small large : Edges Key} (sub : ∀ edge, small edge → large edge)
    {keys : Finset (Location (Slot Key))} {before after : Location (Slot Key) → Word}
    (chain : Chain small keys before after) : Chain large keys before after := by
  unfold Chain at chain ⊢
  exact Relation.ReflTransGen.mono (fun _ _ step => rewrites_mono sub step) _ _ chain

theorem Chain.trans {edges : Edges Key} {keys : Finset (Location (Slot Key))}
    {a b c : Location (Slot Key) → Word} (first : Chain edges keys a b) (second : Chain edges keys b c) :
    Chain edges keys a c :=
  Relation.ReflTransGen.trans first second

/-! ## Configurations and edge effects -/

/-- **A configuration**: the control point of activation 0, the machine's cells, the turns left of
each loop, the outcome and the payload. -/
def config (point : Word) (cells : Key → Word) (remaining : ℕ → Word) (outcome payload : Word) :
    Location (Slot Key) → Word
  | .inl 0 => point
  | .inl (_ + 1) => 0
  | .inr (.cell key) => cells key
  | .inr (.remaining loop) => remaining loop
  | .inr .outcome => outcome
  | .inr .payload => payload

/-- The slots of a configuration. -/
def slots (cells : Key → Word) (remaining : ℕ → Word) (outcome payload : Word) : Slot Key → Word
  | .cell key => cells key
  | .remaining loop => remaining loop
  | .outcome => outcome
  | .payload => payload

omit [DecidableEq Key] in
theorem config_slot (point : Word) (cells : Key → Word) (remaining : ℕ → Word) (outcome payload : Word)
    (slot : Slot Key) : config point cells remaining outcome payload (.inr slot) =
      slots cells remaining outcome payload slot := by
  cases slot <;> rfl

/-- An edge of activation 0. -/
def edge (point next : Word) (effect : Recipe (Slot Key)) : Edge (Slot Key) := ⟨0, point, next, effect⟩

/-- **The finish of an edge of activation 0 on a configuration** is the configuration at the edge's
next point, when the target agrees with the start outside the effect's writes. -/
theorem finish_config (point next : Word) (effect : Recipe (Slot Key))
    {cells cells' : Key → Word} {remaining remaining' : ℕ → Word} {outcome outcome' payload payload' : Word}
    (outside : ∀ slot, slot ∉ effect.writes →
      slots cells remaining outcome payload slot = slots cells' remaining' outcome' payload' slot) :
    (edge point next effect).finish (config point cells remaining outcome payload)
        (config next cells' remaining' outcome' payload') =
      config next cells' remaining' outcome' payload' := by
  funext location
  cases location with
  | inl activation =>
      cases activation with
      | zero => simp [Edge.finish, edge, config]
      | succ a => simp [Edge.finish, edge, config]
  | inr slot =>
      simp only [Edge.finish, overwrite, config_slot]
      split
      · rfl
      · rename_i outside'
        exact outside slot outside'

omit [DecidableEq Key] in
/-- The guard of an edge of activation 0 at a configuration at its point. -/
theorem edge_guard (point next : Word) (effect : Recipe (Slot Key)) (cells cells' : Key → Word)
    (remaining remaining' : ℕ → Word) (outcome outcome' payload payload' : Word)
    (guarded : effect.guard (effect.inputs.map (slots cells remaining outcome payload))
      (effect.outputs.map (slots cells' remaining' outcome' payload')) = true) :
    (edge point next effect).recipe.guard
      ((edge point next effect).recipe.inputs.map (config point cells remaining outcome payload))
      ((edge point next effect).recipe.outputs.map (config next cells' remaining' outcome' payload')) = true := by
  apply (Edge.guard_iff _ _ _).mpr
  refine ⟨rfl, rfl, ?_⟩
  have left : (fun key => config point cells remaining outcome payload (.inr key)) =
      slots cells remaining outcome payload := funext (config_slot point cells remaining outcome payload)
  have right : (fun key => config next cells' remaining' outcome' payload' (.inr key)) =
      slots cells' remaining' outcome' payload' := funext (config_slot next cells' remaining' outcome' payload')
  simp only [edge] at left right ⊢
  rw [left, right]
  exact guarded

/-- **One firing of an edge of the set** moves a configuration at its point to the configuration at
its next point, when the effect's guard accepts and the target agrees outside the writes. -/
theorem moves {edges : Edges Key} {keys : Finset (Location (Slot Key))} (inside : Inside edges keys)
    {point next : Word} {effect : Recipe (Slot Key)} (member : edges (edge point next effect))
    {cells cells' : Key → Word} {remaining remaining' : ℕ → Word} {outcome outcome' payload payload' : Word}
    (guarded : effect.guard (effect.inputs.map (slots cells remaining outcome payload))
      (effect.outputs.map (slots cells' remaining' outcome' payload')) = true)
    (outside : ∀ slot, slot ∉ effect.writes →
      slots cells remaining outcome payload slot = slots cells' remaining' outcome' payload' slot) :
    Chain edges keys (config point cells remaining outcome payload)
      (config next cells' remaining' outcome' payload') := by
  have fired := fires member keys (config point cells remaining outcome payload)
    (config next cells' remaining' outcome' payload') (inside _ member)
    (edge_guard point next effect cells cells' remaining remaining' outcome outcome' payload payload' guarded)
  rw [finish_config point next effect outside] at fired
  exact Relation.ReflTransGen.single fired

/-! ## The edges of control -/

/-- No effect. -/
def jump : Recipe (Slot Key) := ⟨[], [], fun _ _ => true⟩

/-- A test of one cell's word, writing nothing. -/
def test (slot : Slot Key) (accepts : Word → Bool) : Recipe (Slot Key) :=
  ⟨[slot], [], fun inputs outputs => match inputs, outputs with
    | [word], [] => accepts word
    | _, _ => false⟩

/-- A halt: when the words read pass, the outcome word and a payload computed from them. -/
def halting (reads : List (Slot Key)) (passes : List Word → Bool) (status : ExitStatus)
    (payload : List Word → Word) : Recipe (Slot Key) :=
  ⟨reads, [.outcome, .payload], fun inputs outputs => passes inputs && outputs == [status.word, payload inputs]⟩

/-- FUND paid: the receipt grows by the units when the remaining allowance covers them. -/
def paid (budget spent : Key) (units : BitVec 32) : Recipe (Slot Key) :=
  ⟨[.cell budget, .cell spent], [.cell spent], fun inputs outputs => match inputs, outputs with
    | [allowance, receipt], [receipt'] =>
        !decide (allowance - receipt < units.zeroExtend 64) && receipt' == receipt + units.zeroExtend 64
    | _, _ => false⟩

/-- A loop's entry: its bound at most the cap, the index set to `0` and the turns left to the bound. -/
def entering (bound index : Key) (loop : ℕ) (cap : BitVec 32) : Recipe (Slot Key) :=
  ⟨[.cell bound], [.cell index, .remaining loop], fun inputs outputs => match inputs, outputs with
    | [limit], [start, turns] => !decide (cap.toNat < limit.toNat) && start == 0 && turns == limit
    | _, _ => false⟩

/-- A loop's latch: the index advanced, one turn fewer left; for EARLY_EXIT_LOOP, the continuation
`1` first. -/
def advancing (index : Key) (loop : ℕ) (continuation : Option Key) : Recipe (Slot Key) :=
  ⟨.cell index :: .remaining loop :: (continuation.toList.map Slot.cell), [.cell index, .remaining loop],
    fun inputs outputs => match inputs, outputs with
      | position :: turns :: flags, [position', turns'] =>
          flags.all (· == 1) && position' == position + 1 && turns' == turns - 1
      | _, _ => false⟩

/-- A test of the turns left and, for EARLY_EXIT_LOOP, the continuation. -/
def heading (loop : ℕ) (continuation : Key) (accepts : Word → Word → Bool) : Recipe (Slot Key) :=
  ⟨[.remaining loop, .cell continuation], [], fun inputs outputs => match inputs, outputs with
    | [turns, flag], [] => accepts turns flag
    | _, _ => false⟩

/-- Whether a word is neither `0` nor `1`. -/
def notBoolean (word : Word) : Bool := word != 0 && word != 1

/-- **The machine-specific part of compilation**: the cells of registers, allowance and receipt, the
halt point, and the edges of each instruction between two points. -/
structure Layout (Key : Type u) (E : Type v) (withStore : Bool) where
  register : Reg → Key
  budget : Key
  spent : Key
  halt : Word
  instruction : Instruction E withStore → Word → Word → Edges Key

variable {E : Type v} {withStore : Bool}

/-- The point numbered `n`. -/
def pointAt (n : ℕ) : Word := BitVec.ofNat 64 n

/-- The edges of IF on a register. -/
def branchEdges (layout : Layout Key E withStore) (condition : Reg) (entry yes no : Word) : Edges Key :=
  fun e => e = edge entry yes (test (.cell (layout.register condition)) (· == 1)) ∨
    e = edge entry no (test (.cell (layout.register condition)) (· == 0)) ∨
    e = edge entry layout.halt (halting [.cell (layout.register condition)]
      (fun words => words.all notBoolean) .invalidInput (fun _ => ExitStatus.invalidInput.word))

/-- The edges of a loop numbered `loop`: entry, header and latch, with the body from `start` to
`latch`. -/
def loopEdges (layout : Layout Key E withStore) (index bound : Reg) (continuation : Option Reg)
    (cap : BitVec 32) (loop : ℕ) (entry header start latch exit : Word) : Edges Key :=
  fun e =>
    e = edge entry header (entering (layout.register bound) (layout.register index) loop cap) ∨
    e = edge entry layout.halt (halting [.cell (layout.register bound)]
      (fun words => words.all fun limit => decide (cap.toNat < limit.toNat)) .unsupported
      (fun _ => ExitStatus.unsupported.word)) ∨
    e = edge header exit (test (.remaining loop) (· == 0)) ∨
    e = edge latch header (advancing (layout.register index) loop (continuation.map layout.register)) ∨
    (match continuation with
      | none => e = edge header start (test (.remaining loop) (· != 0))
      | some flag =>
          e = edge header start (heading loop (layout.register flag) fun turns word => turns != 0 && word == 1) ∨
          e = edge header exit (heading loop (layout.register flag) fun turns word => turns != 0 && word == 0) ∨
          e = edge header layout.halt (halting [.remaining loop, .cell (layout.register flag)]
            (fun words => match words with | [turns, word] => turns != 0 && notBoolean word | _ => false)
            .invalidInput (fun _ => ExitStatus.invalidInput.word)) ∨
          e = edge latch exit (test (.cell (layout.register flag)) (· == 0)) ∨
          e = edge latch layout.halt (halting [.cell (layout.register flag)] (fun words => words.all notBoolean)
            .invalidInput (fun _ => ExitStatus.invalidInput.word)))

/-- The edges of FUND. -/
def fundEdges (layout : Layout Key E withStore) (units : BitVec 32) (entry exit : Word) : Edges Key :=
  fun e => e = edge entry exit (paid layout.budget layout.spent units) ∨
    e = edge entry layout.halt (halting [.cell layout.budget, .cell layout.spent]
      (fun words => match words with
        | [allowance, receipt] => decide (allowance - receipt < units.zeroExtend 64)
        | _ => false) .exhausted (fun _ => ExitStatus.exhausted.word))

/-- The edge of RETURN. -/
def returnEdges (layout : Layout Key E withStore) (outcome : ExitStatus) (result : Reg) (entry : Word) :
    Edges Key :=
  fun e => e = edge entry layout.halt (halting [.cell (layout.register result)] (fun _ => true) outcome
    (fun words => words.headD 0))

/-- **The edges of a statement** from the entry point to the exit point, its own points and loops
numbered from `next`, and the first number after them. -/
def compile (layout : Layout Key E withStore) :
    Statement E withStore → Word → Word → ℕ → Edges Key × ℕ
  | .skip, entry, exit, next => (fun e => e = edge entry exit jump, next)
  | .instruction code, entry, exit, next => (layout.instruction code entry exit, next)
  | .seq first second, entry, exit, next =>
      ((compile layout first entry (pointAt next) (next + 1)).1.union
        (compile layout second (pointAt next) exit (compile layout first entry (pointAt next) (next + 1)).2).1,
        (compile layout second (pointAt next) exit (compile layout first entry (pointAt next) (next + 1)).2).2)
  | .branch condition yes no, entry, exit, next =>
      ((branchEdges layout condition entry (pointAt next) (pointAt (next + 1))).union
        ((compile layout yes (pointAt next) exit (next + 2)).1.union
          (compile layout no (pointAt (next + 1)) exit (compile layout yes (pointAt next) exit (next + 2)).2).1),
        (compile layout no (pointAt (next + 1)) exit (compile layout yes (pointAt next) exit (next + 2)).2).2)
  | .counted index bound cap body, entry, exit, next =>
      ((loopEdges layout index bound none cap next entry (pointAt next) (pointAt (next + 1))
          (pointAt (next + 2)) exit).union
        (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).1,
        (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).2)
  | .early index bound continuation cap body, entry, exit, next =>
      ((loopEdges layout index bound (some continuation) cap next entry (pointAt next) (pointAt (next + 1))
          (pointAt (next + 2)) exit).union
        (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).1,
        (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).2)
  | .fund units, entry, exit, next => (fundEdges layout units entry exit, next)
  | .ret outcome result, entry, _, next => (returnEdges layout outcome result entry, next)

omit [DecidableEq Key] in
/-- Compilation numbers its loops from `next` on. -/
theorem compile_next (layout : Layout Key E withStore) :
    ∀ (statement : Statement E withStore) (entry exit : Word) (next : ℕ),
      next ≤ (compile layout statement entry exit next).2
  | .skip, _, _, _ => le_rfl
  | .instruction _, _, _, _ => le_rfl
  | .seq first second, entry, exit, next => by
      have one := compile_next layout first entry (pointAt next) (next + 1)
      have two := compile_next layout second (pointAt next) exit
        (compile layout first entry (pointAt next) (next + 1)).2
      simp only [compile]
      omega
  | .branch _ yes no, entry, exit, next => by
      have one := compile_next layout yes (pointAt next) exit (next + 2)
      have two := compile_next layout no (pointAt (next + 1)) exit
        (compile layout yes (pointAt next) exit (next + 2)).2
      simp only [compile]
      omega
  | .counted _ _ _ body, _, _, next => by
      have one := compile_next layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)
      simp only [compile]
      omega
  | .early _ _ _ _ body, _, _, next => by
      have one := compile_next layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)
      simp only [compile]
      omega
  | .fund _, _, _, _ => le_rfl
  | .ret _ _, _, _, _ => le_rfl

/-! ## Runs are chains of firings -/

section Run

variable {σ : Type w} {M : Structured.Machine σ}

/-- **An encoding of a machine's states as cells**: its registers, allowance and receipt are the
layout's cells, and writing a register or paying overwrites exactly that cell. -/
structure Encoding (M : Structured.Machine σ) (layout : Layout Key E withStore) where
  cells : σ → Key → Word
  read : ∀ state register, cells state (layout.register register) = M.read state register
  budget : ∀ state, cells state layout.budget = M.budget state
  spent : ∀ state, cells state layout.spent = M.spent state
  write : ∀ state register value,
    cells (M.write state register value) = Function.update (cells state) (layout.register register) value
  setSpent : ∀ state value,
    cells (M.setSpent state value) = Function.update (cells state) layout.spent value

/-- **The instruction edges realize the instruction steps**: when the instruction's edges have their
cells among `keys`, a step that continues is a chain of firings of the instruction's edges to the
next point, and a step that fails a chain to the halt with the failure as outcome and payload; the
other cells of the run are kept. -/
structure Realizes (M : Structured.Machine σ) (step : σ → Instruction E withStore → Except ExitStatus σ)
    (layout : Layout Key E withStore) (encoding : Encoding M layout)
    (keys : Finset (Location (Slot Key))) : Prop where
  continues : ∀ code point next state after remaining outcome payload,
    Inside (layout.instruction code point next) keys → step state code = .ok after →
    Chain (layout.instruction code point next) keys
      (config point (encoding.cells state) remaining outcome payload)
      (config next (encoding.cells after) remaining outcome payload)
  fails : ∀ code point next state status remaining outcome payload,
    Inside (layout.instruction code point next) keys → step state code = .error status →
    Chain (layout.instruction code point next) keys
      (config point (encoding.cells state) remaining outcome payload)
      (config layout.halt (encoding.cells state) remaining status.word status.word)

/-- **Where a run ends, as a chain of firings** from a configuration: a run that continues at the
exit point with the final state's cells, a run that returns at the halt point with its outcome and
payload; either way the turns left of the loops numbered below `next` are kept. -/
def Ends (layout : Layout Key E withStore) (encoding : Encoding M layout) (edges : Edges Key)
    (keys : Finset (Location (Slot Key))) (start : Location (Slot Key) → Word) (exit : Word) (next : ℕ)
    (remaining : ℕ → Word) : Structured.Flow σ → Prop
  | .continuing after => ∃ remaining' outcome payload, (∀ loop < next, remaining' loop = remaining loop) ∧
      Chain edges keys start (config exit (encoding.cells after) remaining' outcome payload)
  | .returned status payload after => ∃ remaining', (∀ loop < next, remaining' loop = remaining loop) ∧
      Chain edges keys start (config layout.halt (encoding.cells after) remaining' status.word payload)

variable {layout : Layout Key E withStore} {encoding : Encoding M layout}
  {keys : Finset (Location (Slot Key))}

theorem Ends.mono {small large : Edges Key} (sub : ∀ e, small e → large e)
    {start : Location (Slot Key) → Word} {exit : Word} {next : ℕ} {remaining : ℕ → Word} :
    ∀ {flow : Structured.Flow σ}, Ends layout encoding small keys start exit next remaining flow →
      Ends layout encoding large keys start exit next remaining flow
  | .continuing _, ⟨remaining', outcome, payload, kept, chain⟩ =>
      ⟨remaining', outcome, payload, kept, chain.mono sub⟩
  | .returned _ _ _, ⟨remaining', kept, chain⟩ => ⟨remaining', kept, chain.mono sub⟩

/-- A chain to the start of a run, then the run. -/
theorem Ends.prepend {edges : Edges Key} {before start : Location (Slot Key) → Word} {exit : Word}
    {next : ℕ} {remaining : ℕ → Word} (first : Chain edges keys before start) :
    ∀ {flow : Structured.Flow σ}, Ends layout encoding edges keys start exit next remaining flow →
      Ends layout encoding edges keys before exit next remaining flow
  | .continuing _, ⟨remaining', outcome, payload, kept, chain⟩ =>
      ⟨remaining', outcome, payload, kept, first.trans chain⟩
  | .returned _ _ _, ⟨remaining', kept, chain⟩ => ⟨remaining', kept, first.trans chain⟩

/-- A run that keeps the loops below a numbering, with turns-left cells agreeing below a smaller
one, keeps those below the smaller one. -/
theorem Ends.rebase {edges : Edges Key} {start : Location (Slot Key) → Word} {exit : Word}
    {next next' : ℕ} (le : next' ≤ next) {remaining remaining' : ℕ → Word}
    (agree : ∀ loop < next', remaining loop = remaining' loop) :
    ∀ {flow : Structured.Flow σ}, Ends layout encoding edges keys start exit next remaining flow →
      Ends layout encoding edges keys start exit next' remaining' flow
  | .continuing _, ⟨found, outcome, payload, kept, chain⟩ =>
      ⟨found, outcome, payload, fun loop below => (kept loop (by omega)).trans (agree loop below), chain⟩
  | .returned _ _ _, ⟨found, kept, chain⟩ =>
      ⟨found, fun loop below => (kept loop (by omega)).trans (agree loop below), chain⟩

theorem Inside.left {left right : Edges Key} (inside : Inside (left.union right) keys) : Inside left keys :=
  fun e member => inside e (.inl member)

theorem Inside.right {left right : Edges Key} (inside : Inside (left.union right) keys) : Inside right keys :=
  fun e member => inside e (.inr member)

/-- A halting edge's writes. -/
theorem halting_writes (reads : List (Slot Key)) (passes : List Word → Bool) (status : ExitStatus)
    (payload : List Word → Word) :
    (halting reads passes status payload).writes = {.outcome, .payload} := by
  simp [halting, Recipe.writes]

/-- **Halting**: a halting edge whose reads pass moves a configuration to the halt point with its
outcome and payload, the machine's cells and turns kept. -/
theorem halts {edges : Edges Key} (inside : Inside edges keys) {point : Word}
    {reads : List (Slot Key)} {passes : List Word → Bool} {status : ExitStatus} {payload : List Word → Word}
    (member : edges (edge point layout.halt (halting reads passes status payload)))
    (cells : Key → Word) (remaining : ℕ → Word) (outcome payload₀ : Word)
    (passed : passes (reads.map (slots cells remaining outcome payload₀)) = true) :
    Chain edges keys (config point cells remaining outcome payload₀)
      (config layout.halt cells remaining status.word (payload (reads.map (slots cells remaining outcome payload₀)))) := by
  apply moves inside member
  · simp [halting, passed, slots]
  · intro slot outside
    rw [halting_writes] at outside
    cases slot with
    | cell => rfl
    | remaining => rfl
    | outcome => simp at outside
    | payload => simp at outside

/-- A test edge whose word passes moves the control token and nothing else. -/
theorem tests {edges : Edges Key} (inside : Inside edges keys) {point next : Word} {slot : Slot Key}
    {accepts : Word → Bool} (member : edges (edge point next (test slot accepts)))
    (cells : Key → Word) (remaining : ℕ → Word) (outcome payload : Word)
    (passed : accepts (slots cells remaining outcome payload slot) = true) :
    Chain edges keys (config point cells remaining outcome payload) (config next cells remaining outcome payload) :=
  moves inside member (by simpa [test] using passed) (fun _ _ => rfl)

/-- A heading edge whose words pass moves the control token and nothing else. -/
theorem headed {edges : Edges Key} (inside : Inside edges keys) {point next : Word} {loop : ℕ}
    {flag : Key} {accepts : Word → Word → Bool} (member : edges (edge point next (heading loop flag accepts)))
    (cells : Key → Word) (remaining : ℕ → Word) (outcome payload : Word)
    (passed : accepts (remaining loop) (cells flag) = true) :
    Chain edges keys (config point cells remaining outcome payload) (config next cells remaining outcome payload) :=
  moves inside member (by simpa [heading, slots] using passed) (fun _ _ => rfl)

theorem word_succ_ne_zero {turns : ℕ} (small : turns + 1 < 2 ^ 64) : (BitVec.ofNat 64 (turns + 1) : Word) ≠ 0 := by
  intro zero
  have values := congrArg BitVec.toNat zero
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at values
  simp at values

theorem notBoolean_of {word : Word} (zero : word ≠ 0) (one : word ≠ 1) : notBoolean word = true := by
  simp only [notBoolean, Bool.and_eq_true, bne_iff_ne]
  exact ⟨zero, one⟩

theorem word_pred (turns : ℕ) (small : turns + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 (turns + 1) : Word) - 1 = BitVec.ofNat 64 turns := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    simp)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega : turns < 2 ^ 64)]
  simp

/-- **The latch advances**: the index one further, one turn fewer, the control at the header. -/
theorem advances {edges : Edges Key} (inside : Inside edges keys) {latch header : Word} {loop : ℕ}
    {index : Reg} {continuation : Option Key}
    (member : edges (edge latch header (advancing (layout.register index) loop continuation)))
    (state : σ) (remaining : ℕ → Word) (outcome payload : Word) (turns : ℕ) (small : turns + 1 < 2 ^ 64)
    (left : remaining loop = BitVec.ofNat 64 (turns + 1))
    (flags : (continuation.toList.map (encoding.cells state)).all (· == 1) = true) :
    Chain edges keys (config latch (encoding.cells state) remaining outcome payload)
      (config header (encoding.cells (M.write state index (M.read state index + 1)))
        (Function.update remaining loop (BitVec.ofNat 64 turns)) outcome payload) := by
  apply moves inside member
  · have flags' : ((continuation.toList.map Slot.cell).map (slots (encoding.cells state) remaining outcome payload)).all
        (· == 1) = true := by
      rw [List.map_map]
      exact flags
    have position : slots (encoding.cells (M.write state index (M.read state index + 1)))
        (Function.update remaining loop (BitVec.ofNat 64 turns)) outcome payload (.cell (layout.register index)) =
        slots (encoding.cells state) remaining outcome payload (.cell (layout.register index)) + 1 := by
      simp only [slots]
      rw [encoding.write, Function.update_self, encoding.read]
    have turnsLeft : slots (encoding.cells (M.write state index (M.read state index + 1)))
        (Function.update remaining loop (BitVec.ofNat 64 turns)) outcome payload (.remaining loop) =
        slots (encoding.cells state) remaining outcome payload (.remaining loop) - 1 := by
      simp only [slots, Function.update_self, left]
      exact (word_pred turns small).symm
    simp only [advancing, List.map_cons, List.map_nil]
    rw [position, turnsLeft, flags']
    simp
  · intro slot outside
    simp only [advancing, Recipe.writes, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_insert, Finset.mem_singleton, not_or] at outside
    cases slot with
    | cell key =>
        simp only [slots]
        rw [encoding.write, Function.update_of_ne (fun same => outside.1 (by rw [same]))]
    | remaining other =>
        simp only [slots]
        rw [Function.update_of_ne (fun same => outside.2 (by rw [same]))]
    | outcome => rfl
    | payload => rfl

/-- **A loop's turns are a chain of firings** from its header, given the chains of its body. -/
theorem loop_chain {edges bodyEdges : Edges Key}
    {index bound : Reg} {continuation : Option Reg} {cap : BitVec 32} {loop : ℕ}
    {entry header start latch exit : Word}
    (sub : ∀ e, (loopEdges layout index bound continuation cap loop entry header start latch exit).union
      bodyEdges e → edges e)
    (inside : Inside edges keys) (body : σ → Structured.Flow σ)
    (bodyEnds : ∀ state remaining outcome payload, Ends layout encoding bodyEdges keys
      (config start (encoding.cells state) remaining outcome payload) latch (loop + 1) remaining (body state)) :
    ∀ (turns : ℕ) (state : σ) (remaining : ℕ → Word) (outcome payload : Word), turns < 2 ^ 64 →
      remaining loop = BitVec.ofNat 64 turns →
      Ends layout encoding edges keys (config header (encoding.cells state) remaining outcome payload) exit loop
        remaining (Structured.loop M body index continuation turns state)
  | 0, state, remaining, outcome, payload, _, left => by
      refine ⟨remaining, outcome, payload, fun _ _ => rfl, ?_⟩
      exact tests inside (sub _ (.inl (.inr (.inr (.inl rfl))))) _ remaining outcome payload
        (by simp [slots, left])
  | turns + 1, state, remaining, outcome, payload, small, left => by
      have nonzero := word_succ_ne_zero small
      -- the rest of the loop after a turn of the body that continues with `following`
      have resume : ∀ following remaining' outcome' payload',
          remaining' loop = BitVec.ofNat 64 (turns + 1) → (∀ l < loop, remaining' l = remaining l) →
          Chain edges keys (config header (encoding.cells state) remaining outcome payload)
            (config latch (encoding.cells following) remaining' outcome' payload') →
          Ends layout encoding edges keys (config header (encoding.cells state) remaining outcome payload) exit loop
            remaining (Structured.continueLoop M following continuation fun next =>
              Structured.loop M body index continuation turns (M.write next index (M.read next index + 1))) := by
        intro following remaining' outcome' payload' left' kept toLatch
        have later : ∀ flags, (flags.map (encoding.cells following)).all (· == 1) = true →
            (continuation.map layout.register).toList = flags →
            Ends layout encoding edges keys (config header (encoding.cells state) remaining outcome payload) exit loop
              remaining (Structured.loop M body index continuation turns
                (M.write following index (M.read following index + 1))) := by
          intro flags passing same
          have advanced := advances (encoding := encoding) inside (sub _ (.inl (.inr (.inr (.inr (.inl rfl))))))
            following remaining' outcome' payload' turns small left' (by rw [same]; exact passing)
          have rest := loop_chain sub inside body bodyEnds turns
            (M.write following index (M.read following index + 1)) (Function.update remaining' loop
              (BitVec.ofNat 64 turns)) outcome' payload' (by omega) (by simp)
          have whole := Ends.prepend (toLatch.trans advanced) rest
          cases flow : Structured.loop M body index continuation turns
              (M.write following index (M.read following index + 1)) with
          | continuing final =>
              rw [flow] at whole
              obtain ⟨remaining'', outcome'', payload'', kept'', chain⟩ := whole
              refine ⟨remaining'', outcome'', payload'', fun l below => ?_, chain⟩
              rw [kept'' l below, Function.update_of_ne (by omega), kept l below]
          | returned status payload'' final =>
              rw [flow] at whole
              obtain ⟨remaining'', kept'', chain⟩ := whole
              refine ⟨remaining'', fun l below => ?_, chain⟩
              rw [kept'' l below, Function.update_of_ne (by omega), kept l below]
        cases continuation with
        | none => exact later [] (by simp) rfl
        | some flag =>
            simp only [Structured.continueLoop]
            by_cases one : M.read following flag = 1
            · rw [ite_eq_left one]
              exact later [layout.register flag] (by simp only [List.map_cons, List.map_nil, encoding.read, one]; rfl) rfl
            · rw [ite_eq_right one]
              by_cases zero : M.read following flag = 0
              · rw [ite_eq_left zero]
                refine ⟨remaining', outcome', payload', kept, toLatch.trans ?_⟩
                have member := sub _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
                exact tests inside member _ remaining' outcome' payload' (by simp only [slots, encoding.read, zero]; rfl)
              · rw [ite_eq_right zero]
                refine ⟨remaining', kept, toLatch.trans ?_⟩
                have member := sub _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))
                have halted := halts (layout := layout) inside member (encoding.cells following) remaining' outcome'
                  payload' (by simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, slots,
                    encoding.read, notBoolean_of zero one, Bool.and_true])
                simpa [Structured.fail] using halted
      -- the turn itself
      have enter : ∀ (toStart : Chain edges keys (config header (encoding.cells state) remaining outcome payload)
          (config start (encoding.cells state) remaining outcome payload)),
          Ends layout encoding edges keys (config header (encoding.cells state) remaining outcome payload) exit loop
            remaining ((body state).thenContinue fun following =>
              Structured.continueLoop M following continuation fun next =>
                Structured.loop M body index continuation turns (M.write next index (M.read next index + 1))) := by
        intro toStart
        have ran := bodyEnds state remaining outcome payload
        cases flow : body state with
        | continuing following =>
            rw [flow] at ran
            obtain ⟨remaining', outcome', payload', kept, chain⟩ := ran
            exact resume following remaining' outcome' payload' (by rw [kept loop (by omega), left])
              (fun l below => kept l (by omega)) (toStart.trans (chain.mono fun e member => sub e (.inr member)))
        | returned status payload' final =>
            rw [flow] at ran
            obtain ⟨remaining', kept, chain⟩ := ran
            exact ⟨remaining', fun l below => kept l (by omega),
              toStart.trans (chain.mono fun e member => sub e (.inr member))⟩
      cases continuation with
      | none =>
          exact enter (tests inside (sub _ (.inl (.inr (.inr (.inr (.inr rfl)))))) _ remaining outcome payload
            (by simp only [slots, left]; exact bne_iff_ne.mpr nonzero))
      | some flag =>
          simp only [Structured.loop, Structured.continueLoop]
          by_cases one : M.read state flag = 1
          · rw [ite_eq_left one]
            exact enter (headed inside (sub _ (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))) _ remaining outcome
              payload (by rw [left, encoding.read, one, Bool.and_eq_true]; exact ⟨bne_iff_ne.mpr nonzero, rfl⟩))
          · rw [ite_eq_right one]
            by_cases zero : M.read state flag = 0
            · rw [ite_eq_left zero]
              exact ⟨remaining, outcome, payload, fun _ _ => rfl,
                headed inside (sub _ (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) _ remaining outcome payload
                  (by rw [left, encoding.read, zero, Bool.and_eq_true]; exact ⟨bne_iff_ne.mpr nonzero, rfl⟩)⟩
            · rw [ite_eq_right zero]
              refine ⟨remaining, fun _ _ => rfl, ?_⟩
              have member := sub _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
              have halted := halts (layout := layout) inside member (encoding.cells state) remaining outcome payload
                (by
                  simp only [List.map_cons, List.map_nil, slots, left, encoding.read]
                  rw [Bool.and_eq_true]
                  exact ⟨bne_iff_ne.mpr nonzero, notBoolean_of zero one⟩)
              simpa [Structured.fail] using halted

/-- **A loop is a chain of firings**: its entry halts with `unsupported` when the bound is above
the cap, and otherwise sets the index to `0` and the turns left to the bound, then runs its turns. -/
theorem loop_entry_chain (instruction : σ → Instruction E withStore → Except ExitStatus σ)
    {bodyEdges : Edges Key} (index bound : Reg) (continuation : Option Reg) (cap : BitVec 32)
    (body : Statement E withStore) (entry exit : Word) (next : ℕ)
    (inside : Inside ((loopEdges layout index bound continuation cap next entry (pointAt next)
      (pointAt (next + 1)) (pointAt (next + 2)) exit).union bodyEdges) keys)
    (state : σ) (remaining : ℕ → Word) (outcome payload : Word)
    (bodyEnds : ∀ state remaining outcome payload, Ends layout encoding bodyEdges keys
      (config (pointAt (next + 1)) (encoding.cells state) remaining outcome payload) (pointAt (next + 2))
      (next + 3) remaining (Structured.execute M instruction state body)) :
    Ends layout encoding ((loopEdges layout index bound continuation cap next entry (pointAt next)
        (pointAt (next + 1)) (pointAt (next + 2)) exit).union bodyEdges) keys
      (config entry (encoding.cells state) remaining outcome payload) exit next remaining
      (if cap.toNat < (M.read state bound).toNat then Structured.fail .unsupported state
        else Structured.loop M (fun following => Structured.execute M instruction following body) index
          continuation (M.read state bound).toNat (M.write state index 0)) := by
  by_cases above : cap.toNat < (M.read state bound).toNat
  · rw [ite_eq_left above]
    refine ⟨remaining, fun _ _ => rfl, ?_⟩
    have halted := halts (layout := layout) inside (.inl (.inr (.inl rfl))) (encoding.cells state) remaining
      outcome payload (by
        simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, slots, encoding.read, above,
          decide_true, Bool.and_true])
    simpa [Structured.fail] using halted
  · rw [ite_eq_right above]
    have entered : Chain ((loopEdges layout index bound continuation cap next entry (pointAt next)
        (pointAt (next + 1)) (pointAt (next + 2)) exit).union bodyEdges) keys
        (config entry (encoding.cells state) remaining outcome payload)
        (config (pointAt next) (encoding.cells (M.write state index 0))
          (Function.update remaining next (M.read state bound)) outcome payload) := by
      apply moves inside (.inl (.inl rfl))
      · simp only [entering, List.map_cons, List.map_nil, slots]
        rw [encoding.write, Function.update_self, Function.update_self, encoding.read, decide_eq_false above]
        simp
      · intro slot outside
        cases slot with
        | cell key =>
            have different : key ≠ layout.register index := fun same => outside (by
              simp [entering, Recipe.writes, same])
            simp only [slots]
            rw [encoding.write, Function.update_of_ne different]
        | remaining other =>
            have different : other ≠ next := fun same => outside (by simp [entering, Recipe.writes, same])
            simp only [slots]
            rw [Function.update_of_ne different]
        | outcome => rfl
        | payload => rfl
    have looped := loop_chain (fun _ member => member) inside
      (fun following => Structured.execute M instruction following body)
      (fun s r o p => (bodyEnds s r o p).rebase (by omega) (fun _ _ => rfl))
      (M.read state bound).toNat (M.write state index 0) (Function.update remaining next (M.read state bound))
      outcome payload (M.read state bound).isLt (by simp)
    exact (Ends.prepend entered looped).rebase (next' := next) le_rfl
      (fun loop below => Function.update_of_ne (Nat.ne_of_lt below) _ _)

/-- **A run of a statement is a chain of firings of its edges**: from the configuration at the
entry point with a state's cells, a run that continues is a chain of firings to the configuration at
the exit point with the final state's cells, and a run that returns a chain to the halt point with
the final state's cells, its outcome and its payload. The turns left of the loops numbered below the
statement's own are kept. -/
theorem run_is_chain (instruction : σ → Instruction E withStore → Except ExitStatus σ)
    (realizes : Realizes M instruction layout encoding keys) :
    ∀ (statement : Statement E withStore) (entry exit : Word) (next : ℕ) (state : σ)
      (remaining : ℕ → Word) (outcome payload : Word),
      Inside (compile layout statement entry exit next).1 keys →
      Ends layout encoding (compile layout statement entry exit next).1 keys
        (config entry (encoding.cells state) remaining outcome payload) exit next remaining
        (Structured.execute M instruction state statement)
  | .skip, entry, exit, next, state, remaining, outcome, payload, inside =>
      ⟨remaining, outcome, payload, fun _ _ => rfl, moves inside rfl rfl (fun _ _ => rfl)⟩
  | .instruction code, entry, exit, next, state, remaining, outcome, payload, inside => by
      simp only [Structured.execute]
      cases ran : instruction state code with
      | ok after =>
          exact ⟨remaining, outcome, payload, fun _ _ => rfl,
            realizes.continues code entry exit state after remaining outcome payload inside ran⟩
      | error status =>
          exact ⟨remaining, fun _ _ => rfl,
            realizes.fails code entry exit state status remaining outcome payload inside ran⟩
  | .seq first second, entry, exit, next, state, remaining, outcome, payload, inside => by
      have inside' : Inside ((compile layout first entry (pointAt next) (next + 1)).1.union
          (compile layout second (pointAt next) exit (compile layout first entry (pointAt next) (next + 1)).2).1)
          keys := inside
      have one := run_is_chain instruction realizes first entry (pointAt next) (next + 1) state remaining outcome
        payload inside'.left
      show Ends layout encoding ((compile layout first entry (pointAt next) (next + 1)).1.union
          (compile layout second (pointAt next) exit (compile layout first entry (pointAt next) (next + 1)).2).1)
        keys _ exit next remaining ((Structured.execute M instruction state first).thenContinue
          fun following => Structured.execute M instruction following second)
      cases flow : Structured.execute M instruction state first with
      | continuing middle =>
          rw [flow] at one
          obtain ⟨remaining₁, outcome₁, payload₁, kept₁, chain₁⟩ := one
          have two := run_is_chain instruction realizes second (pointAt next) exit
            (compile layout first entry (pointAt next) (next + 1)).2 middle remaining₁ outcome₁ payload₁ inside'.right
          have bound := compile_next layout first entry (pointAt next) (next + 1)
          exact (Ends.prepend (chain₁.mono fun _ member => .inl member)
            (two.mono fun _ member => .inr member)).rebase (by omega)
              (fun loop below => kept₁ loop (by omega))
      | returned status payload' final =>
          rw [flow] at one
          obtain ⟨remaining₁, kept₁, chain₁⟩ := one
          exact ⟨remaining₁, fun loop below => kept₁ loop (by omega), chain₁.mono fun _ member => .inl member⟩
  | .branch condition yes no, entry, exit, next, state, remaining, outcome, payload, inside => by
      have inside' : Inside ((branchEdges layout condition entry (pointAt next) (pointAt (next + 1))).union
          ((compile layout yes (pointAt next) exit (next + 2)).1.union
            (compile layout no (pointAt (next + 1)) exit (compile layout yes (pointAt next) exit (next + 2)).2).1))
          keys := inside
      show Ends layout encoding ((branchEdges layout condition entry (pointAt next) (pointAt (next + 1))).union
          ((compile layout yes (pointAt next) exit (next + 2)).1.union
            (compile layout no (pointAt (next + 1)) exit (compile layout yes (pointAt next) exit (next + 2)).2).1))
        keys _ exit next remaining (Structured.execute M instruction state (.branch condition yes no))
      simp only [Structured.execute]
      by_cases one : M.read state condition = 1
      · rw [ite_eq_left one]
        have toYes := tests inside' (.inl (.inl rfl)) (encoding.cells state) remaining outcome payload
          (by simp only [slots, encoding.read, one]; rfl)
        have rest := run_is_chain instruction realizes yes (pointAt next) exit (next + 2) state remaining outcome
          payload inside'.right.left
        exact (Ends.prepend toYes (rest.mono fun _ member => .inr (.inl member))).rebase (by omega)
          (fun _ _ => rfl)
      · rw [ite_eq_right one]
        by_cases zero : M.read state condition = 0
        · rw [ite_eq_left zero]
          have toNo := tests inside' (.inl (.inr (.inl rfl))) (encoding.cells state) remaining outcome payload
            (by simp only [slots, encoding.read, zero]; rfl)
          have rest := run_is_chain instruction realizes no (pointAt (next + 1)) exit
            (compile layout yes (pointAt next) exit (next + 2)).2 state remaining outcome payload inside'.right.right
          have bound := compile_next layout yes (pointAt next) exit (next + 2)
          exact (Ends.prepend toNo (rest.mono fun _ member => .inr (.inr member))).rebase (by omega)
            (fun _ _ => rfl)
        · rw [ite_eq_right zero]
          refine ⟨remaining, fun _ _ => rfl, ?_⟩
          have halted := halts (layout := layout) inside' (.inl (.inr (.inr rfl))) (encoding.cells state) remaining
            outcome payload (by
              simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, slots, encoding.read,
                notBoolean_of zero one, Bool.and_true])
          simpa [Structured.fail] using halted
  | .counted index bound cap body, entry, exit, next, state, remaining, outcome, payload, inside => by
      have inside' : Inside ((loopEdges layout index bound none cap next entry (pointAt next) (pointAt (next + 1))
          (pointAt (next + 2)) exit).union (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).1)
          keys := inside
      show Ends layout encoding ((loopEdges layout index bound none cap next entry (pointAt next)
          (pointAt (next + 1)) (pointAt (next + 2)) exit).union
          (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).1)
        keys _ exit next remaining (Structured.execute M instruction state (.counted index bound cap body))
      exact loop_entry_chain instruction index bound none cap body entry exit next inside' state
        remaining outcome payload (fun state remaining outcome payload =>
          run_is_chain instruction realizes body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3) state
            remaining outcome payload inside'.right)
  | .early index bound continuation cap body, entry, exit, next, state, remaining, outcome, payload, inside => by
      have inside' : Inside ((loopEdges layout index bound (some continuation) cap next entry (pointAt next)
          (pointAt (next + 1)) (pointAt (next + 2)) exit).union
          (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).1) keys := inside
      show Ends layout encoding ((loopEdges layout index bound (some continuation) cap next entry (pointAt next)
          (pointAt (next + 1)) (pointAt (next + 2)) exit).union
          (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).1)
        keys _ exit next remaining (Structured.execute M instruction state (.early index bound continuation cap body))
      exact loop_entry_chain instruction index bound (some continuation) cap body entry exit next inside'
        state remaining outcome payload (fun state remaining outcome payload =>
          run_is_chain instruction realizes body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3) state
            remaining outcome payload inside'.right)
  | .fund units, entry, exit, next, state, remaining, outcome, payload, inside => by
      have inside' : Inside (fundEdges layout units entry exit) keys := inside
      show Ends layout encoding (fundEdges layout units entry exit) keys _ exit next remaining
        (Structured.fund M state units)
      simp only [Structured.fund]
      by_cases short : M.budget state - M.spent state < units.zeroExtend 64
      · rw [ite_eq_left short]
        refine ⟨remaining, fun _ _ => rfl, ?_⟩
        have halted := halts (layout := layout) inside' (.inr rfl) (encoding.cells state) remaining outcome payload
          (by simp only [List.map_cons, List.map_nil, slots, encoding.budget, encoding.spent, short,
            decide_true])
        simpa [Structured.fail] using halted
      · rw [ite_eq_right short]
        refine ⟨remaining, outcome, payload, fun _ _ => rfl, moves inside' (.inl rfl) ?_ ?_⟩
        · simp only [paid, List.map_cons, List.map_nil, slots]
          rw [encoding.setSpent, Function.update_self, encoding.budget, encoding.spent, decide_eq_false short]
          simp
        · intro slot outside
          cases slot with
          | cell key =>
              have different : key ≠ layout.spent := fun same => outside (by simp [paid, Recipe.writes, same])
              simp only [slots]
              rw [encoding.setSpent, Function.update_of_ne different]
          | remaining => rfl
          | outcome => rfl
          | payload => rfl
  | .ret status result, entry, _, next, state, remaining, outcome, payload, inside => by
      have inside' : Inside (returnEdges layout status result entry) keys := inside
      show Ends layout encoding (returnEdges layout status result entry) keys _ _ next remaining
        (Structured.execute M instruction state (.ret status result))
      refine ⟨remaining, fun _ _ => rfl, ?_⟩
      have halted := halts (layout := layout) inside' rfl (encoding.cells state) remaining outcome payload rfl
      simpa [slots, encoding.read] using halted

end Run

end Mettapedia.Machines.TIsa.StatementEdges
