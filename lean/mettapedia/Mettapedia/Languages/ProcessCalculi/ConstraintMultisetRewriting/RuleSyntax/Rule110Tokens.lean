module

public import Mettapedia.Computability.CellularAutomata

/-!
# Erasing the one-use tokens from a generation-stamped cellular automaton

The store has at most one cell row and one token per destination. Every
production reads only rows of its named source generation. In the generation
rules a missing destination enables production. In the flat rules the token
enables it, and producing the destination consumes the token. These two
tests agree on reachable stores. The local rule is arbitrary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Rule110Tokens

open Mettapedia.Computability.CellularAutomata (LocalRule rule110)

variable {Pos : Type} [DecidableEq Pos]

abbrev Key (Pos : Type) := Nat × Pos
abbrev Rows (Pos : Type) := Key Pos → Option Bool

structure Program (Pos : Type) where
  left : Pos → Pos
  right : Pos → Pos
  localRule : LocalRule Bool
  horizon : Nat

structure TokenStore (Pos : Type) where
  rows : Rows Pos
  todo : Key Pos → Bool

def destination (source : Key Pos) : Key Pos := (source.1 + 1, source.2)

def available (program : Program Pos) (rows : Rows Pos) (key : Key Pos) : Bool :=
  decide (0 < key.1 ∧ key.1 ≤ program.horizon) && (rows key).isNone

def reads (program : Program Pos) (rows : Rows Pos) (source : Key Pos) : Option Bool := do
  let l ← rows (source.1, program.left source.2)
  let c ← rows source
  let r ← rows (source.1, program.right source.2)
  pure (program.localRule l c r)

def generationStep (program : Program Pos) (rows : Rows Pos) (source : Key Pos) : Option (Rows Pos) :=
  if available program rows (destination source) then
    (reads program rows source).map fun bit => Function.update rows (destination source) (some bit)
  else none

def flatStep (program : Program Pos) (store : TokenStore Pos) (source : Key Pos) : Option (TokenStore Pos) :=
  if store.todo (destination source) then
    (reads program store.rows source).map fun bit =>
      ⟨Function.update store.rows (destination source) (some bit),
        Function.update store.todo (destination source) false⟩
  else none

/-- Precisely one token for each unfilled destination in the horizon. -/
def Valid (program : Program Pos) (store : TokenStore Pos) : Prop :=
  ∀ key, store.todo key = available program store.rows key

def initial (program : Program Pos) (row : Pos → Bool) : TokenStore Pos :=
  let rows : Rows Pos := fun key => if key.1 = 0 then some (row key.2) else none
  ⟨rows, available program rows⟩

omit [DecidableEq Pos] in
theorem initial_valid (program : Program Pos) (row : Pos → Bool) : Valid program (initial program row) :=
  fun _ => rfl

theorem erase_step (program : Program Pos) (store : TokenStore Pos) (valid : Valid program store)
    (source : Key Pos) :
    (flatStep program store source).map TokenStore.rows = generationStep program store.rows source := by
  unfold flatStep generationStep
  rw [valid]
  split
  · cases reads program store.rows source <;> rfl
  · rfl

theorem valid_after_step (program : Program Pos) (store next : TokenStore Pos) (source : Key Pos)
    (valid : Valid program store) (fired : flatStep program store source = some next) : Valid program next := by
  unfold flatStep at fired
  split at fired
  · cases value : reads program store.rows source with
    | none => simp [value] at fired
    | some bit =>
        simp only [value, Option.map_some, Option.some.injEq] at fired
        subst next
        intro key
        by_cases hit : key = destination source
        · subst key
          simp [available]
        · simpa [available, Function.update_of_ne hit] using valid key
  · simp at fired

def run {Store : Type} (step : Store → Key Pos → Option Store) : List (Key Pos) → Store → Option Store
  | [], store => some store
  | source :: tail, store => (step store source).bind (run step tail)

/-- Every schedule has the same enabled prefixes and cells after erasure.
Independent cells may be interleaved freely, including across generations. -/
theorem erase_run (program : Program Pos) (schedule : List (Key Pos)) (store : TokenStore Pos)
    (valid : Valid program store) :
    (run (flatStep program) schedule store).map TokenStore.rows =
      run (generationStep program) schedule store.rows := by
  induction schedule generalizing store with
  | nil => rfl
  | cons source tail ih =>
      have erased := erase_step program store valid source
      cases fired : flatStep program store source with
      | none => simp [run, fired, ← erased]
      | some next =>
          simp only [run, ← erased, fired, Option.map_some]
          exact ih next (valid_after_step program store next source valid fired)

def generation (program : Program Pos) (row : Pos → Bool) : Nat → Pos → Bool
  | 0 => row
  | n + 1 => fun pos =>
      let previous := generation program row n
      program.localRule (previous (program.left pos)) (previous pos) (previous (program.right pos))

def HasGenerationValues (program : Program Pos) (row : Pos → Bool) (cells : Rows Pos) : Prop :=
  ∀ key bit, cells key = some bit → bit = generation program row key.1 key.2

omit [DecidableEq Pos] in
theorem initial_values (program : Program Pos) (row : Pos → Bool) :
    HasGenerationValues program row (initial program row).rows := by
  rintro ⟨time, position⟩ bit present
  by_cases zero : time = 0
  · subst time
    simpa [initial, generation, eq_comm] using present
  · simp [initial, zero] at present

omit [DecidableEq Pos] in
theorem reads_generation (program : Program Pos) (row : Pos → Bool) (cells : Rows Pos)
    (valid : HasGenerationValues program row cells) (source : Key Pos) (value : Bool)
    (observed : reads program cells source = some value) :
    value = generation program row (source.1 + 1) source.2 := by
  unfold reads at observed
  cases l : cells (source.1, program.left source.2) with
  | none => simp [l] at observed
  | some left =>
      cases c : cells source with
      | none => simp [l, c] at observed
      | some mid =>
          cases r : cells (source.1, program.right source.2) with
          | none => simp [l, c, r] at observed
          | some right =>
              simp [l, c, r] at observed
              rw [← observed, valid _ _ l, valid _ _ c, valid _ _ r]
              rfl

theorem generation_values_after_step (program : Program Pos) (row : Pos → Bool)
    (cells next : Rows Pos) (valid : HasGenerationValues program row cells) (source : Key Pos)
    (fired : generationStep program cells source = some next) : HasGenerationValues program row next := by
  unfold generationStep at fired
  split at fired
  · cases value : reads program cells source with
    | none => simp [value] at fired
    | some bit =>
        simp only [value, Option.map_some, Option.some.injEq] at fired
        subst next
        intro key actual present
        by_cases hit : key = destination source
        · subst key
          have same : bit = actual := by simpa using present
          subst actual
          exact reads_generation program row cells valid source bit value
        · exact valid key actual (by simpa only [Function.update_of_ne hit] using present)
  · simp at fired

theorem generation_values_run (program : Program Pos) (row : Pos → Bool) (schedule : List (Key Pos))
    (cells next : Rows Pos) (valid : HasGenerationValues program row cells)
    (fired : run (generationStep program) schedule cells = some next) : HasGenerationValues program row next := by
  induction schedule generalizing cells with
  | nil =>
      change some cells = some next at fired
      have same := Option.some.inj fired
      subst next
      exact valid
  | cons source tail ih =>
      cases first : generationStep program cells source with
      | none => simp [run, first] at fired
      | some reached =>
          exact ih reached (generation_values_after_step program row cells reached valid source first)
            (by simpa [run, first] using fired)

/-- All cells produced by the flat rule cases agree with the synchronous
evolution, even when a schedule interleaves cells of different generations. -/
theorem flat_run_values (program : Program Pos) (row : Pos → Bool) (schedule : List (Key Pos))
    (final : TokenStore Pos) (fired : run (flatStep program) schedule (initial program row) = some final) :
    HasGenerationValues program row final.rows := by
  have erased := erase_run program schedule (initial program row) (initial_valid program row)
  rw [fired] at erased
  exact generation_values_run program row schedule _ _ (initial_values program row) erased.symm

def HasSeed (row : Pos → Bool) (cells : Rows Pos) : Prop :=
  ∀ pos, cells (0, pos) = some (row pos)

theorem generation_step_keeps_seed (program : Program Pos) (row : Pos → Bool)
    (cells next : Rows Pos) (seed : HasSeed row cells) (source : Key Pos)
    (fired : generationStep program cells source = some next) : HasSeed row next := by
  unfold generationStep at fired
  split at fired
  · cases value : reads program cells source with
    | none => simp [value] at fired
    | some bit =>
        simp only [value, Option.map_some, Option.some.injEq] at fired
        subst next
        intro pos
        have other : (0, pos) ≠ destination source := by
          intro same
          have time := congrArg Prod.fst same
          simp [destination] at time
        simpa only [Function.update_of_ne other] using seed pos
  · simp at fired

theorem generation_run_keeps_seed (program : Program Pos) (row : Pos → Bool)
    (schedule : List (Key Pos)) (cells next : Rows Pos) (seed : HasSeed row cells)
    (fired : run (generationStep program) schedule cells = some next) : HasSeed row next := by
  induction schedule generalizing cells with
  | nil =>
      change some cells = some next at fired
      have same := Option.some.inj fired
      subst next
      exact seed
  | cons source tail ih =>
      cases first : generationStep program cells source with
      | none => simp [run, first] at fired
      | some reached =>
          exact ih reached (generation_step_keeps_seed program row cells reached seed source first)
            (by simpa [run, first] using fired)

theorem complete_at_quiescence (program : Program Pos) (row : Pos → Bool) (cells : Rows Pos)
    (seed : HasSeed row cells) (stopped : ∀ source, generationStep program cells source = none)
    (time : Nat) (bounded : time ≤ program.horizon) : ∀ pos, ∃ bit, cells (time, pos) = some bit := by
  induction time with
  | zero => intro pos; exact ⟨_, seed pos⟩
  | succ time ih =>
      intro pos
      cases existsCell : cells (time + 1, pos) with
      | some bit => exact ⟨bit, rfl⟩
      | none =>
          have previous := ih (Nat.le_of_succ_le bounded)
          obtain ⟨left, hl⟩ := previous (program.left pos)
          obtain ⟨middle, hc⟩ := previous pos
          obtain ⟨right, hr⟩ := previous (program.right pos)
          have impossible := stopped (time, pos)
          simp [generationStep, destination, available, existsCell, bounded, reads, hl, hc, hr] at impossible

/-- A finished flat schedule has exactly the intended cells through the
horizon. Erasure identifies complete outcomes as well as partial prefixes. -/
theorem flat_quiescence_exact (program : Program Pos) (row : Pos → Bool) (schedule : List (Key Pos))
    (final : TokenStore Pos) (fired : run (flatStep program) schedule (initial program row) = some final)
    (stopped : ∀ source, flatStep program final source = none)
    (time : Nat) (bounded : time ≤ program.horizon) (pos : Pos) :
    final.rows (time, pos) = some (generation program row time pos) := by
  have remainsValid : ∀ schedule start, Valid program start →
      run (flatStep program) schedule start = some final → Valid program final := by
    intro schedule
    induction schedule with
    | nil =>
        intro start valid finished
        change some start = some final at finished
        rw [← Option.some.inj finished]
        exact valid
    | cons source tail ih =>
        intro start valid finished
        cases first : flatStep program start source with
        | none => simp [run, first] at finished
        | some reached =>
            exact ih reached (valid_after_step program start reached source valid first)
              (by simpa [run, first] using finished)
  have valid := remainsValid schedule (initial program row) (initial_valid program row) fired
  have erased := erase_run program schedule (initial program row) (initial_valid program row)
  rw [fired] at erased
  have seed := generation_run_keeps_seed program row schedule _ _ (fun _ => rfl) erased.symm
  have cellsStopped (source : Key Pos) : generationStep program final.rows source = none := by
    rw [← erase_step program final valid source, stopped source]
    rfl
  obtain ⟨bit, present⟩ := complete_at_quiescence program row final.rows seed cellsStopped time bounded pos
  rw [present, flat_run_values program row schedule final fired _ _ present]

/-- The eight cases used in the flat program, in the order of its rules. -/
def flatRule110 : Bool → Bool → Bool → Bool
  | true, true, true => false
  | true, true, false => true
  | true, false, true => true
  | true, false, false => false
  | false, true, true => true
  | false, true, false => true
  | false, false, true => true
  | false, false, false => false

theorem flat_table_exact (left center right : Bool) : flatRule110 left center right = rule110 left center right := by
  cases left <;> cases center <;> cases right <;> rfl

theorem missing_token_witness :
    let program : Program Bool := ⟨not, not, rule110, 1⟩
    let start := initial program id
    let missing := { start with todo := fun _ => false }
    (generationStep program start.rows (0, false)).isSome = true ∧
      (flatStep program missing (0, false)).isSome = false := by decide

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Rule110Tokens
