module

public import Mettapedia.Machines.TIsa.FrameWords

/-!
# Admission of t-ISA programs, and its soundness

Admission assigns each program point a typing: for each register a type or
nothing. Types are sets of words: `U64` holds every word, `U32Z` the words
below `2^32`, `I32S` the sign extensions of 32-bit words, `BOOL` the words 0
and 1, and `PTR(r)` the positions of region `r` from its base to one past its
end. `v0` is the frame: it has no value type, is never written, and is reached
only by frame loads, which name a frame word rather than `v0`. BOOL lies within `U32Z` and
`I32S`, and every type within `U64`; where paths meet a register gets the
least type holding both (`Ty.join`), and has no type if it has none on either
path.

The instruction rules check that every read register has a type of the kind
the instruction requires, that the written register is not locked (`v0`
always, a loop's index and bound inside its body), that region operands name
declared regions through pointers into them, and that BOOL results come only
from BOOL operations on BOOL operands. A branch tests a BOOL register. A loop
locks its index and bound, requires an integer bound, a BOOL continuation and
a positive cap, and checks its body at its invariant: the least typing above
its entry typing that the body preserves (`fixpoint`, at most 37 rounds). A
branch that always returns contributes nothing to the meeting typing. An
admitted program returns on every path.

**Soundness.** A state satisfies a typing when every typed register holds a
word of its type (`Inv`). From a state that satisfies an admitted statement's
typing and whose frame records its capabilities (`Valid`), a run of
the statement that continues ends in a state satisfying the statement's
output typing, with the same capabilities and frame; a statement admitted as
always returning never continues (`admitStmt_sound`). The invariant therefore
holds at every statement boundary a run reaches, through every loop
iteration. An admitted program started in a state satisfying its entry typing
always ends with a return or a failure (`program_returns`). This discharges
the typing premises of the execution theorems: a branch condition holds a
Boolean word (`branch_boolean`, the premise of `WordExecution.branch_bool`),
and a pointer register lies in its region (`pointer_in_region`, the pointer
bounds of `WordExecution.Access`). Loads and stores of every width are
covered: a load writes a word of its declared type, checked and normalized
from the bytes it reads, and a store writes only bytes.

The controls refuse a loop body that writes its locked index, a pointer that
a loop moves into another region and that is then used as the first region's
pointer, and a BOOL sum.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.TypeAdmission

open SourceSyntax WordExecution

/-! ## Types as sets of words -/

inductive Ty where
  | u64 | u32z | i32s | boolean
  | pointer (region : Region)
  deriving DecidableEq, Repr

/-- The words of a type, for the capabilities of a state. -/
def Ty.Holds (regions : Region → Capability) : Ty → Word → Prop
  | .u64, _ => True
  | .u32z, value => ScalarType.u32z.ValidWord value
  | .i32s, value => ScalarType.i32s.ValidWord value
  | .boolean, value => ScalarType.boolean.ValidWord value
  | .pointer region, value =>
      (regions region).base.toNat ≤ value.toNat ∧
        value.toNat ≤ (regions region).base.toNat + (regions region).length.toNat

/-- The least type holding both. -/
def Ty.join (a b : Ty) : Ty :=
  if a = b then a else
  match a, b with
  | .boolean, .u32z => .u32z
  | .u32z, .boolean => .u32z
  | .boolean, .i32s => .i32s
  | .i32s, .boolean => .i32s
  | _, _ => .u64

private theorem boolean_u32z {value : Word} (holds : value = 0 ∨ value = 1) : value.toNat < 2 ^ 32 := by
  rcases holds with rfl | rfl <;> decide

private theorem boolean_i32s {value : Word} (holds : value = 0 ∨ value = 1) :
    (value.extractLsb' 0 32).signExtend 64 = value := by
  rcases holds with rfl | rfl <;> decide

theorem Ty.holds_join_left (regions : Region → Capability) (a b : Ty) (value : Word)
    (holds : a.Holds regions value) : (a.join b).Holds regions value := by
  unfold Ty.join
  split_ifs with same
  · exact holds
  · cases a <;> cases b <;>
      first
      | exact absurd rfl same
      | exact True.intro
      | exact holds
      | exact boolean_u32z holds
      | exact boolean_i32s holds

theorem Ty.holds_join_right (regions : Region → Capability) (a b : Ty) (value : Word)
    (holds : b.Holds regions value) : (a.join b).Holds regions value := by
  unfold Ty.join
  split_ifs with same
  · subst same
    exact holds
  · cases a <;> cases b <;>
      first
      | exact absurd rfl same
      | exact True.intro
      | exact holds
      | exact boolean_u32z holds
      | exact boolean_i32s holds

/-! ## Typings and the invariant -/

abbrev Typing := Reg → Option Ty

/-- Every typed register holds a word of its type. -/
def Inv (typing : Typing) (state : State) : Prop :=
  ∀ register ty, typing register = some ty → ty.Holds state.regions (state.registers register)

/-- Where paths meet. -/
def joinTyping (left right : Typing) : Typing := fun register =>
  match left register, right register with
  | some a, some b => some (a.join b)
  | _, _ => none

theorem inv_join_left {left right : Typing} {state : State} (inv : Inv left state) :
    Inv (joinTyping left right) state := by
  intro register ty typed
  cases one : left register with
  | none => simp [joinTyping, one] at typed
  | some a =>
    cases two : right register with
    | none => simp [joinTyping, one, two] at typed
    | some b =>
      simp only [joinTyping, one, two, Option.some.injEq] at typed
      subst typed
      exact Ty.holds_join_left _ a b _ (inv register a one)

theorem inv_join_right {left right : Typing} {state : State} (inv : Inv right state) :
    Inv (joinTyping left right) state := by
  intro register ty typed
  cases one : left register with
  | none => simp [joinTyping, one] at typed
  | some a =>
    cases two : right register with
    | none => simp [joinTyping, one, two] at typed
    | some b =>
      simp only [joinTyping, one, two, Option.some.injEq] at typed
      subst typed
      exact Ty.holds_join_right _ a b _ (inv register b two)

theorem inv_write {typing : Typing} {state : State} (inv : Inv typing state) (register : Reg)
    (ty : Ty) (value : Word) (holds : ty.Holds state.regions value) :
    Inv (Function.update typing register (some ty)) (state.write register value) := by
  intro other kind typed
  by_cases same : other = register
  · subst same
    simp only [Function.update_self, Option.some.injEq] at typed
    subst typed
    simpa [State.write] using holds
  · rw [Function.update_of_ne same] at typed
    simpa [State.write, Function.update_of_ne same] using inv other kind typed

/-- A register typed `U64` or untyped accepts any word. -/
theorem inv_write_free {typing : Typing} {state : State} (inv : Inv typing state) (register : Reg)
    (free : typing register = some .u64 ∨ typing register = none) (value : Word) :
    Inv typing (state.write register value) := by
  intro other kind typed
  by_cases same : other = register
  · subst same
    rcases free with free | free <;> rw [free] at typed <;> cases typed
    exact True.intro
  · simpa [State.write, Function.update_of_ne same] using inv other kind typed

/-- The frame's region descriptor words record the capabilities. -/
abbrev Valid (state : State) : Prop := FrameWords.Coherent state

/-! ## The instruction rules -/

def declared (decls : List RegionDecl) (region : Region) : Bool :=
  match decls[region.val]? with
  | some decl => decl.mode != .absent
  | none => false

def writable (decls : List RegionDecl) (region : Region) : Bool :=
  match decls[region.val]? with
  | some decl => decl.mode == .readWrite
  | none => false

def integer : TypeTag → Option Ty
  | .u64 => some .u64
  | .u32z => some .u32z
  | .i32s => some .i32s
  | .uninit | .boolean | .pointer => none

/-- An integer or BOOL type. -/
def valueType : TypeTag → Option Ty
  | .u64 => some .u64
  | .u32z => some .u32z
  | .i32s => some .i32s
  | .boolean => some .boolean
  | .uninit | .pointer => none

/-- MOV: an untyped annotation copies the source's type. -/
def moveType (ty : TypeTag) (source : Ty) : Option Ty :=
  match ty with
  | .uninit => some source
  | .boolean => if source = .boolean then some .boolean else none
  | .pointer =>
      match source with
      | .pointer region => some (.pointer region)
      | _ => none
  | .u64 => some .u64
  | .u32z => some .u32z
  | .i32s => some .i32s

def selectType (ty : TypeTag) (yes no : Ty) : Option Ty :=
  match ty with
  | .uninit => none
  | .boolean => if yes = .boolean ∧ no = .boolean then some .boolean else none
  | .pointer =>
      match yes, no with
      | .pointer one, .pointer two => if one = two then some (.pointer one) else none
      | _, _ => none
  | .u64 => some .u64
  | .u32z => some .u32z
  | .i32s => some .i32s

/-- A frame word: a pointer only from a declared region's pointer word. -/
def frameType (decls : List RegionDecl) (ty : TypeTag) (slot : Fin 24) : Option Ty :=
  match ty with
  | .uninit => none
  | .pointer =>
      if h : slot.val < 18 ∧ slot.val % 2 = 0 then
        if declared decls ⟨slot.val / 2, by omega⟩ then some (.pointer ⟨slot.val / 2, by omega⟩) else none
      else none
  | .u64 => some .u64
  | .u32z => some .u32z
  | .i32s => some .i32s
  | .boolean => some .boolean

def admitInstr (decls : List RegionDecl) (locked : List Reg) (typing : Typing) : Instr → Option Typing
  | .immediate ty dst value =>
      if dst ∈ locked then none else
      match valueType ty with
      | some t =>
          if (ty = .u32z → value.toNat < 2 ^ 32) ∧ (ty = .boolean → value.toNat ≤ 1)
          then some (Function.update typing dst (some t)) else none
      | none => none
  | .move ty dst source =>
      if dst ∈ locked then none else
      match typing source with
      | some s => (moveType ty s).map fun t => Function.update typing dst (some t)
      | none => none
  | .binary operation ty dst left right =>
      if dst ∈ locked then none else
      match typing left, typing right with
      | some a, some b =>
          if ty = .boolean then
            if (operation = .band ∨ operation = .bor ∨ operation = .bxor) ∧ a = .boolean ∧ b = .boolean
            then some (Function.update typing dst (some .boolean)) else none
          else (integer ty).map fun t => Function.update typing dst (some t)
      | _, _ => none
  | .shift _ ty dst source amount =>
      if dst ∈ locked ∨ typing source = none then none else
      match integer ty with
      | some t =>
          if amount < (if ScalarInstructions.narrow ty then 32 else 64)
          then some (Function.update typing dst (some t)) else none
      | none => none
  | .extract ty dst source low width =>
      if dst ∈ locked ∨ typing source = none then none else
      match integer ty with
      | some t =>
          if 0 < width ∧ low + width ≤ 64 then some (Function.update typing dst (some t)) else none
      | none => none
  | .compare _ _ dst left right =>
      if dst ∈ locked ∨ typing left = none then none else
      match right with
      | .register other =>
          if typing other = none then none else some (Function.update typing dst (some .boolean))
      | .immediate _ => some (Function.update typing dst (some .boolean))
  | .select ty dst condition yes no =>
      if dst ∈ locked ∨ typing condition ≠ some .boolean then none else
      match typing yes, typing no with
      | some a, some b => (selectType ty a b).map fun t => Function.update typing dst (some t)
      | _, _ => none
  | .address region dst base index _ _ =>
      if dst ∈ locked ∨ declared decls region = false ∨ typing base ≠ some (.pointer region) then none
      else
      match index with
      | some other =>
          if typing other = none then none else some (Function.update typing dst (some (.pointer region)))
      | none => some (Function.update typing dst (some (.pointer region)))
  | .load ty _ region dst base _ =>
      if dst ∈ locked ∨ declared decls region = false ∨ typing base ≠ some (.pointer region) then none
      else (valueType ty).map fun t => Function.update typing dst (some t)
  | .loadFrame ty dst slot =>
      if dst ∈ locked then none
      else (frameType decls ty slot).map fun t => Function.update typing dst (some t)
  | .store _ region base _ value =>
      if writable decls region = false ∨ typing base ≠ some (.pointer region) ∨ typing value = none then none
      else some typing
  | .checked _ dst left right =>
      if dst ∈ locked ∨ typing left = none ∨ typing right = none then none
      else some (Function.update typing dst (some .u64))

/-! ## Soundness of the instruction rules -/

private theorem integer_holds {ty : TypeTag} {t : Ty} (typed : integer ty = some t)
    (regions : Region → Capability) (value : Word) :
    t.Holds regions (ScalarInstructions.normalize ty value) := by
  cases ty <;> cases typed <;>
    first
    | exact True.intro
    | exact ScalarType.normalize_valid .u32z value
    | exact ScalarType.normalize_valid .i32s value

private theorem small_boolean {value : Word} (small : value.toNat ≤ 1) : value = 0 ∨ value = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with zero | one
  · exact .inl (BitVec.eq_of_toNat_eq (by simp [zero]))
  · exact .inr (BitVec.eq_of_toNat_eq (by simp [one]))

private theorem checkedWord_holds {ty : TypeTag} {t : Ty} (typed : valueType ty = some t)
    (regions : Region → Capability) {word value : Word}
    (checked : MemoryInstructions.checkedWord ty word = some value) : t.Holds regions value := by
  unfold MemoryInstructions.checkedWord at checked
  split_ifs at checked with inputs
  cases checked
  cases ty <;> cases typed
  · exact True.intro
  · exact ScalarType.normalize_valid .u32z word
  · exact ScalarType.normalize_valid .i32s word
  · simp [ScalarInstructions.boolInputs] at inputs
    exact small_boolean inputs

private theorem boolean_operation (operation : Binary)
    (allowed : operation = .band ∨ operation = .bor ∨ operation = .bxor) {x y : Word}
    (left : x = 0 ∨ x = 1) (right : y = 0 ∨ y = 1) :
    operation.evaluate x y = 0 ∨ operation.evaluate x y = 1 := by
  rcases allowed with rfl | rfl | rfl <;> rcases left with rfl | rfl <;> rcases right with rfl | rfl <;>
    decide

private theorem scalar_ok {state after : State} {code : Instr} {dst : Reg}
    (destination : code.destination? = some dst) (ran : scalarInstruction state code = .ok after) :
    ∃ value, ScalarInstructions.evaluate code (code.reads.map state.registers) = some value ∧
      after = state.write dst value := by
  unfold scalarInstruction at ran
  rw [destination] at ran
  simp only at ran
  split at ran
  · rename_i value evaluated
    cases ran
    exact ⟨value, evaluated, rfl⟩
  · cases ran

private theorem address_bounds {range : ByteRange} {pointer index scale formed : Nat}
    {displacement : Int}
    (formedSome : MemoryInstructions.address? range pointer index scale displacement = some formed) :
    range.base ≤ formed ∧ formed ≤ range.stop ∧ formed < 2 ^ 64 := by
  obtain ⟨intermediate, _, second⟩ := (MemoryInstructions.address?_iff _ _ _ _ _ _).mp formedSome
  obtain ⟨admitted, rfl⟩ := (checkedAddress?_iff _ _ _ _ _ _).mp second
  obtain ⟨-, -, -, -, -, -, -, -, nonnegative, below, lower, upper⟩ := admitted
  omega

private theorem selectType_holds {ty : TypeTag} {a b t : Ty} (selected : selectType ty a b = some t)
    (regions : Region → Capability) {x y : Word} (one : a.Holds regions x) (two : b.Holds regions y)
    (p : Prop) [Decidable p] :
    t.Holds regions (ScalarInstructions.normalize ty (if p then x else y)) := by
  cases ty with
  | uninit => cases selected
  | boolean =>
    simp only [selectType] at selected
    split_ifs at selected with both
    cases selected
    obtain ⟨rfl, rfl⟩ := both
    simp only [ScalarInstructions.normalize]
    split
    · exact one
    · exact two
  | pointer =>
    cases a <;> cases b <;> simp only [selectType] at selected <;> try cases selected
    rename_i first second
    split_ifs at selected with same
    cases selected
    subst same
    simp only [ScalarInstructions.normalize]
    split
    · exact one
    · exact two
  | u64 => cases selected; exact True.intro
  | u32z => cases selected; exact ScalarType.normalize_valid .u32z _
  | i32s => cases selected; exact ScalarType.normalize_valid .i32s _

private theorem refuse_eq_some {α : Type} {p : Prop} [Decidable p] {x : Option α} {y : α} :
    (if p then none else x) = some y ↔ ¬p ∧ x = some y := by
  split_ifs <;> simp_all

private theorem accept_eq_some {α : Type} {p : Prop} [Decidable p] {x y : α} :
    (if p then some x else none) = some y ↔ p ∧ x = y := by
  split_ifs <;> simp_all

private theorem except_refuse {ε α : Type} {p : Prop} [Decidable p] {e : ε} {x : Except ε α} {y : α} :
    (if p then .error e else x) = .ok y ↔ ¬p ∧ x = .ok y := by
  split_ifs <;> simp_all

/-- Each admitted instruction that completes writes a word of its result type
and keeps the capabilities and the frame. -/
theorem instruction_sound (decls : List RegionDecl) (locked : List Reg) {typing next : Typing}
    {state after : State} (code : Instr) (admitted : admitInstr decls locked typing code = some next)
    (inv : Inv typing state) (valid : Valid state) (ran : instruction state code = .ok after) :
    Inv next after ∧ after.regions = state.regions ∧ after.frame = state.frame := by
  cases code with
  | immediate ty dst value =>
    obtain ⟨result, evaluated, rfl⟩ := scalar_ok (code := (.immediate ty dst value)) (dst := dst) rfl ran
    simp only [admitInstr, refuse_eq_some] at admitted
    obtain ⟨_, admitted⟩ := admitted
    cases typed : valueType ty with
    | none => simp [typed] at admitted
    | some t =>
      simp only [typed, accept_eq_some] at admitted
      obtain ⟨conditions, rfl⟩ := admitted
      refine ⟨inv_write inv dst t result ?_, rfl, rfl⟩
      simp only [Instruction.reads, List.map_nil, ScalarInstructions.evaluate,
        Option.some.injEq] at evaluated
      subst evaluated
      cases ty <;> cases typed
      · exact True.intro
      · exact ScalarType.normalize_valid .u32z value
      · exact ScalarType.normalize_valid .i32s value
      · exact small_boolean (conditions.2 rfl)
  | move ty dst source =>
    obtain ⟨result, evaluated, rfl⟩ := scalar_ok (code := (.move ty dst source)) (dst := dst) rfl ran
    simp only [admitInstr, refuse_eq_some] at admitted
    obtain ⟨_, admitted⟩ := admitted
    cases typedSource : typing source with
    | none => simp [typedSource] at admitted
    | some s =>
      simp only [typedSource] at admitted
      obtain ⟨t, moved, rfl⟩ := Option.map_eq_some_iff.mp admitted
      refine ⟨inv_write inv dst t result ?_, rfl, rfl⟩
      have holds := inv source s typedSource
      simp only [Instruction.reads, List.map_cons, List.map_nil, ScalarInstructions.evaluate,
        accept_eq_some] at evaluated
      obtain ⟨_, rfl⟩ := evaluated
      cases ty with
      | uninit =>
        cases moved
        exact holds
      | boolean =>
        simp only [moveType, accept_eq_some] at moved
        obtain ⟨rfl, rfl⟩ := moved
        exact holds
      | pointer =>
        cases s <;> simp only [moveType] at moved <;> cases moved
        exact holds
      | u64 =>
        cases moved
        exact True.intro
      | u32z =>
        cases moved
        exact ScalarType.normalize_valid .u32z _
      | i32s =>
        cases moved
        exact ScalarType.normalize_valid .i32s _
  | binary operation ty dst left right =>
    obtain ⟨result, evaluated, rfl⟩ := scalar_ok (code := (.binary operation ty dst left right)) (dst := dst) rfl ran
    simp only [admitInstr, refuse_eq_some] at admitted
    obtain ⟨_, admitted⟩ := admitted
    cases typedLeft : typing left with
    | none => simp [typedLeft] at admitted
    | some a =>
      cases typedRight : typing right with
      | none => simp [typedLeft, typedRight] at admitted
      | some b =>
        simp only [typedLeft, typedRight] at admitted
        simp only [Instruction.reads, List.map_cons, List.map_nil, ScalarInstructions.evaluate,
          accept_eq_some] at evaluated
        obtain ⟨_, rfl⟩ := evaluated
        by_cases isBool : ty = .boolean
        · subst isBool
          simp only [↓reduceIte, accept_eq_some] at admitted
          obtain ⟨allowed, rfl⟩ := admitted
          refine ⟨inv_write inv dst .boolean _ ?_, rfl, rfl⟩
          have one := inv left a typedLeft
          have two := inv right b typedRight
          rw [allowed.2.1] at one
          rw [allowed.2.2] at two
          exact boolean_operation operation allowed.1 one two
        · simp only [isBool, ↓reduceIte] at admitted
          obtain ⟨t, typed, rfl⟩ := Option.map_eq_some_iff.mp admitted
          exact ⟨inv_write inv dst t _ (integer_holds typed _ _), rfl, rfl⟩
  | shift operation ty dst source amount =>
    obtain ⟨result, evaluated, rfl⟩ := scalar_ok (code := (.shift operation ty dst source amount)) (dst := dst) rfl ran
    simp only [admitInstr, refuse_eq_some] at admitted
    obtain ⟨_, admitted⟩ := admitted
    cases typed : integer ty with
    | none => simp [typed] at admitted
    | some t =>
      simp only [typed, accept_eq_some] at admitted
      obtain ⟨_, rfl⟩ := admitted
      refine ⟨inv_write inv dst t result ?_, rfl, rfl⟩
      simp only [Instruction.reads, List.map_cons, List.map_nil, ScalarInstructions.evaluate,
        ScalarInstructions.shiftWord, accept_eq_some] at evaluated
      obtain ⟨_, rfl⟩ := evaluated
      split
      · exact integer_holds typed _ _
      · rename_i wide
        cases ty <;> cases typed
        · exact True.intro
        · exact absurd rfl wide
        · exact absurd rfl wide
  | extract ty dst source low width =>
    obtain ⟨result, evaluated, rfl⟩ := scalar_ok (code := (.extract ty dst source low width)) (dst := dst) rfl ran
    simp only [admitInstr, refuse_eq_some] at admitted
    obtain ⟨_, admitted⟩ := admitted
    cases typed : integer ty with
    | none => simp [typed] at admitted
    | some t =>
      simp only [typed, accept_eq_some] at admitted
      obtain ⟨_, rfl⟩ := admitted
      refine ⟨inv_write inv dst t result ?_, rfl, rfl⟩
      simp only [Instruction.reads, List.map_cons, List.map_nil, ScalarInstructions.evaluate,
        accept_eq_some] at evaluated
      obtain ⟨_, rfl⟩ := evaluated
      exact integer_holds typed _ _
  | compare condition ty dst left right =>
    obtain ⟨result, evaluated, rfl⟩ := scalar_ok (code := (.compare condition ty dst left right)) (dst := dst) rfl ran
    simp only [admitInstr, refuse_eq_some] at admitted
    obtain ⟨_, admitted⟩ := admitted
    have written : next = Function.update typing dst (some .boolean) := by
      cases right with
      | register other =>
        simp only [refuse_eq_some, Option.some.injEq] at admitted
        exact admitted.2.symm
      | immediate _ =>
        simp only [Option.some.injEq] at admitted
        exact admitted.symm
    subst written
    refine ⟨inv_write inv dst .boolean result ?_, rfl, rfl⟩
    cases right <;>
      simp only [Instruction.reads, List.map_cons, List.map_nil, ScalarInstructions.evaluate,
        ScalarInstructions.compareWords, Option.some.injEq] at evaluated <;>
      (subst evaluated; exact booleanWord_valid _)
  | select ty dst condition yes no =>
    obtain ⟨result, evaluated, rfl⟩ := scalar_ok (code := (.select ty dst condition yes no)) (dst := dst) rfl ran
    simp only [admitInstr, refuse_eq_some] at admitted
    obtain ⟨_, admitted⟩ := admitted
    cases typedYes : typing yes with
    | none => simp [typedYes] at admitted
    | some a =>
      cases typedNo : typing no with
      | none => simp [typedYes, typedNo] at admitted
      | some b =>
        simp only [typedYes, typedNo] at admitted
        obtain ⟨t, selected, rfl⟩ := Option.map_eq_some_iff.mp admitted
        refine ⟨inv_write inv dst t result ?_, rfl, rfl⟩
        simp only [Instruction.reads, List.map_cons, List.map_nil, ScalarInstructions.evaluate,
          accept_eq_some] at evaluated
        obtain ⟨_, rfl⟩ := evaluated
        exact selectType_holds selected _ (inv yes a typedYes) (inv no b typedNo) _
  | address region dst base index scale displacement =>
    simp only [admitInstr, refuse_eq_some] at admitted
    obtain ⟨_, admitted⟩ := admitted
    have written : next = Function.update typing dst (some (.pointer region)) := by
      cases index with
      | some other =>
        simp only [refuse_eq_some, Option.some.injEq] at admitted
        exact admitted.2.symm
      | none =>
        simp only [Option.some.injEq] at admitted
        exact admitted.symm
    subst written
    simp only [instruction, except_refuse] at ran
    obtain ⟨_, ran⟩ := ran
    split at ran
    · rename_i formed formedSome
      cases ran
      obtain ⟨lower, upper, small⟩ := address_bounds formedSome
      refine ⟨inv_write inv dst _ _ ?_, rfl, rfl⟩
      simp only [Ty.Holds, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      exact ⟨lower, upper⟩
    · cases ran
  | load ty width region dst base displacement =>
    simp only [admitInstr, refuse_eq_some] at admitted
    obtain ⟨_, admitted⟩ := admitted
    obtain ⟨t, typed, rfl⟩ := Option.map_eq_some_iff.mp admitted
    simp only [instruction, except_refuse] at ran
    obtain ⟨_, ran⟩ := ran
    split at ran
    · split at ran
      · rename_i value checked
        cases ran
        exact ⟨inv_write inv dst t value (checkedWord_holds typed _ checked), rfl, rfl⟩
      · cases ran
    · cases ran
  | loadFrame ty dst slot =>
    simp only [admitInstr, refuse_eq_some] at admitted
    obtain ⟨_, admitted⟩ := admitted
    obtain ⟨t, typed, rfl⟩ := Option.map_eq_some_iff.mp admitted
    simp only [instruction] at ran
    split at ran
    · rename_i value checked
      cases ran
      refine ⟨inv_write inv dst t value ?_, rfl, rfl⟩
      cases ty with
      | uninit => cases typed
      | pointer =>
        simp only [frameType] at typed
        split_ifs at typed with inside
        cases typed
        simp only [MemoryInstructions.checkedWord, ScalarInstructions.boolInputs,
          ScalarInstructions.normalize] at checked
        simp at checked
        subst checked
        have slotIs : FrameWords.pointerSlot ⟨slot.val / 2, by omega⟩ = slot := by
          apply Fin.ext
          simp only [FrameWords.pointerSlot]
          omega
        have notAllowance : slot ≠ 20 := fun same => by
          have := congrArg Fin.val same
          simp at this
          omega
        have notReceipt : slot ≠ 21 := fun same => by
          have := congrArg Fin.val same
          simp at this
          omega
        have base := (valid ⟨slot.val / 2, by omega⟩).1
        rw [slotIs] at base
        simp only [State.frameWord, notAllowance, notReceipt, ↓reduceIte, Ty.Holds, base]
        omega
      | u64 =>
        cases typed
        exact checkedWord_holds (ty := .u64) rfl _ checked
      | u32z =>
        cases typed
        exact checkedWord_holds (ty := .u32z) rfl _ checked
      | i32s =>
        cases typed
        exact checkedWord_holds (ty := .i32s) rfl _ checked
      | boolean =>
        cases typed
        exact checkedWord_holds (ty := .boolean) rfl _ checked
    · cases ran
  | store width region base displacement value =>
    simp only [admitInstr, refuse_eq_some, Option.some.injEq] at admitted
    obtain ⟨_, rfl⟩ := admitted
    simp only [instruction, except_refuse] at ran
    obtain ⟨_, ran⟩ := ran
    split at ran
    · cases ran
      exact ⟨inv, rfl, rfl⟩
    · cases ran
  | checked operation dst left right =>
    simp only [admitInstr, refuse_eq_some, Option.some.injEq] at admitted
    obtain ⟨_, rfl⟩ := admitted
    simp only [instruction, except_refuse] at ran
    obtain ⟨_, ran⟩ := ran
    cases ran
    exact ⟨inv_write inv dst .u64 _ True.intro, rfl, rfl⟩

/-! ## Statements -/

/-- A loop bound: an integer register. -/
def integerTyped (typing : Typing) (register : Reg) : Prop :=
  typing register = some .u64 ∨ typing register = some .u32z ∨ typing register = some .i32s

instance (typing : Typing) (register : Reg) : Decidable (integerTyped typing register) := by
  unfold integerTyped
  infer_instance

/-- Two typings agree at every register. -/
def sameTyping (left right : Typing) : Bool :=
  (List.finRange 12).all fun register => decide (left register = right register)

theorem sameTyping_eq {left right : Typing} (same : sameTyping left right = true) : left = right := by
  funext register
  exact of_decide_eq_true (List.all_eq_true.mp same register (List.mem_finRange register))

/-- The rounds of a loop invariant: each round widens some register, at most
three times per register. -/
def rounds : ℕ := 37

/-- The invariant of a loop body: from the entry typing, join the body's exit
typing until nothing changes. A body that always returns keeps its entry
typing. -/
def fixpoint (admitBody : Typing → Option (Typing × Bool)) : ℕ → Typing → Option Typing
  | 0, _ => none
  | fuel + 1, typing =>
      match admitBody typing with
      | none => none
      | some (after, returns) =>
          if returns then some typing
          else if sameTyping (joinTyping typing after) typing then some typing
          else fixpoint admitBody fuel (joinTyping typing after)

theorem fixpoint_sound {admitBody : Typing → Option (Typing × Bool)} :
    ∀ (fuel : ℕ) (start invariant : Typing), fixpoint admitBody fuel start = some invariant →
      (∀ state, Inv start state → Inv invariant state) ∧
      ∃ after returns, admitBody invariant = some (after, returns) ∧
        (returns = true ∨ ∀ state, Inv after state → Inv invariant state)
  | 0, _, _, found => by cases found
  | fuel + 1, start, invariant, found => by
      simp only [fixpoint] at found
      split at found
      · cases found
      · rename_i after returns body
        split_ifs at found with ended same
        · cases found
          exact ⟨fun _ inv => inv, after, returns, body, .inl ended⟩
        · cases found
          refine ⟨fun _ inv => inv, after, returns, body, .inr fun state inv => ?_⟩
          rw [← sameTyping_eq same]
          exact inv_join_right inv
        · obtain ⟨widen, rest⟩ := fixpoint_sound fuel _ _ found
          exact ⟨fun state inv => widen state (inv_join_left inv), rest⟩

private theorem join_u64 (t : Ty) : Ty.join .u64 t = .u64 := by
  cases t <;> rfl

/-- A register entering the invariant as `U64` or untyped stays so. -/
theorem fixpoint_free {admitBody : Typing → Option (Typing × Bool)} (register : Reg) :
    ∀ (fuel : ℕ) (start invariant : Typing), fixpoint admitBody fuel start = some invariant →
      (start register = some .u64 ∨ start register = none) →
        (invariant register = some .u64 ∨ invariant register = none)
  | 0, _, _, found, _ => by cases found
  | fuel + 1, start, invariant, found, free => by
      simp only [fixpoint] at found
      split at found
      · cases found
      · rename_i after returns body
        split_ifs at found
        · cases found
          exact free
        · cases found
          exact free
        · apply fixpoint_free register fuel _ _ found
          rcases free with free | free
          · cases other : after register with
            | none => exact .inr (by simp [joinTyping, free, other])
            | some t => exact .inl (by simp [joinTyping, free, other, join_u64])
          · exact .inr (by simp [joinTyping, free])

def admitStmt (decls : List RegionDecl) : List Reg → Typing → Stmt → Option (Typing × Bool)
  | _, typing, .skip => some (typing, false)
  | locked, typing, .instruction code =>
      (admitInstr decls locked typing code).map fun next => (next, false)
  | locked, typing, .seq first second =>
      match admitStmt decls locked typing first with
      | none => none
      | some (middle, one) =>
          match admitStmt decls locked middle second with
          | none => none
          | some (after, two) => some (after, one || two)
  | locked, typing, .branch condition yes no =>
      if typing condition ≠ some .boolean then none else
      match admitStmt decls locked typing yes, admitStmt decls locked typing no with
      | some (left, one), some (right, two) =>
          some (if one then right else if two then left else joinTyping left right, one && two)
      | _, _ => none
  | locked, typing, .counted index bound cap body =>
      if index ∈ locked ∨ ¬integerTyped typing bound ∨ index = bound ∨ cap.toNat = 0 then none else
      (fixpoint (fun start => admitStmt decls (index :: bound :: locked) start body) rounds
        (Function.update typing index (some .u64))).map fun invariant => (invariant, false)
  | locked, typing, .early index bound continuation cap body =>
      if index ∈ locked ∨ ¬integerTyped typing bound ∨ index = bound ∨ cap.toNat = 0 ∨
          continuation = index ∨ continuation = bound ∨ typing continuation ≠ some .boolean then none
      else
      match fixpoint (fun start => admitStmt decls (index :: bound :: locked) start body) rounds
          (Function.update typing index (some .u64)) with
      | some invariant =>
          if invariant continuation = some .boolean then some (invariant, false) else none
      | none => none
  | _, typing, .ret outcome source =>
      if typing source = none ∨ ¬(outcome = .completed ∨ outcome = .refused ∨ outcome = .unsupported)
      then none else some (typing, true)
  | _, typing, .fund units => if units.toNat = 0 then none else some (typing, false)

/-! ## Soundness of the statement rules -/

theorem valid_of_same {state after : State} (valid : Valid state) (regions : after.regions = state.regions)
    (frame : after.frame = state.frame) : Valid after := by
  intro region
  rw [regions, frame]
  exact valid region

private theorem thenContinue_continuing {first : Flow} {next : State → Flow} {after : State}
    (ran : first.thenContinue next = .continuing after) :
    ∃ middle, first = .continuing middle ∧ next middle = .continuing after := by
  cases first with
  | continuing middle => exact ⟨middle, rfl, ran⟩
  | returned => cases ran

private theorem continueLoop_cases (state : State) (guard : Option Reg) (next : State → Flow)
    (after : State) (ran : continueLoop state guard next = .continuing after) :
    after = state ∨ next state = .continuing after := by
  cases guard with
  | none => exact .inr ran
  | some condition =>
    simp only [continueLoop] at ran
    split_ifs at ran
    · exact .inr ran
    · cases ran
      exact .inl rfl
    · cases ran

/-- The invariant of a loop holds at every turn and after the loop. -/
theorem loop_sound {invariant : Typing} {body : State → Flow} (index : Reg) (guard : Option Reg)
    (free : invariant index = some .u64 ∨ invariant index = none)
    (bodySound : ∀ state, Inv invariant state → Valid state → ∀ after, body state = .continuing after →
      Inv invariant after ∧ after.regions = state.regions ∧ after.frame = state.frame) :
    ∀ (count : ℕ) (state : State), Inv invariant state → Valid state →
      ∀ after, loop body index guard count state = .continuing after →
        Inv invariant after ∧ after.regions = state.regions ∧ after.frame = state.frame
  | 0, state, inv, _, after, ran => by
      cases ran
      exact ⟨inv, rfl, rfl⟩
  | count + 1, state, inv, valid, after, ran => by
      simp only [loop] at ran
      rcases continueLoop_cases state guard _ after ran with same | started
      · subst same
        exact ⟨inv, rfl, rfl⟩
      · obtain ⟨following, bodyRan, rest⟩ := thenContinue_continuing started
        obtain ⟨inv₁, regions₁, frame₁⟩ := bodySound state inv valid following bodyRan
        rcases continueLoop_cases following guard _ after rest with same | latched
        · subst same
          exact ⟨inv₁, regions₁, frame₁⟩
        · obtain ⟨inv₂, regions₂, frame₂⟩ :=
            loop_sound index guard free bodySound count _
              (inv_write_free inv₁ index free (following.registers index + 1))
              (valid_of_same valid regions₁ frame₁) after latched
          exact ⟨inv₂, regions₂.trans regions₁, frame₂.trans frame₁⟩

/-- **Soundness of admission.** From a state satisfying the typing of an
admitted statement, a run of the statement that continues ends in a state
satisfying the statement's output typing, keeps the capabilities and the
frame, and the statement was not admitted as always returning. -/
theorem admitStmt_sound (decls : List RegionDecl) :
    ∀ (statement : Stmt) (locked : List Reg) (typing output : Typing) (returns : Bool),
      admitStmt decls locked typing statement = some (output, returns) →
      ∀ state, Inv typing state → Valid state →
        ∀ after, execute state statement = .continuing after →
          returns = false ∧ Inv output after ∧ after.regions = state.regions ∧ after.frame = state.frame := by
  intro statement
  induction statement with
  | skip =>
    intro locked typing output returns admitted state inv _ after ran
    simp only [admitStmt, Option.some.injEq, Prod.mk.injEq] at admitted
    obtain ⟨rfl, rfl⟩ := admitted
    cases ran
    exact ⟨rfl, inv, rfl, rfl⟩
  | instruction code =>
    intro locked typing output returns admitted state inv valid after ran
    simp only [admitStmt] at admitted
    obtain ⟨next, admittedCode, same⟩ := Option.map_eq_some_iff.mp admitted
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    simp only [execute] at ran
    split at ran
    · rename_i following ok
      cases ran
      exact ⟨rfl, instruction_sound decls locked code admittedCode inv valid ok⟩
    · cases ran
  | seq first second ihFirst ihSecond =>
    intro locked typing output returns admitted state inv valid after ran
    simp only [admitStmt] at admitted
    split at admitted
    · cases admitted
    · rename_i middle one firstAdmitted
      split at admitted
      · cases admitted
      · rename_i final two secondAdmitted
        simp only [Option.some.injEq, Prod.mk.injEq] at admitted
        obtain ⟨rfl, rfl⟩ := admitted
        simp only [execute] at ran
        obtain ⟨mid, firstRan, secondRan⟩ := thenContinue_continuing ran
        obtain ⟨oneFalse, inv₁, regions₁, frame₁⟩ :=
          ihFirst locked typing middle one firstAdmitted state inv valid mid firstRan
        obtain ⟨twoFalse, inv₂, regions₂, frame₂⟩ :=
          ihSecond locked middle final two secondAdmitted mid inv₁ (valid_of_same valid regions₁ frame₁)
            after secondRan
        subst oneFalse
        subst twoFalse
        exact ⟨rfl, inv₂, regions₂.trans regions₁, frame₂.trans frame₁⟩
  | branch condition yes no ihYes ihNo =>
    intro locked typing output returns admitted state inv valid after ran
    simp only [admitStmt, refuse_eq_some] at admitted
    obtain ⟨_, admitted⟩ := admitted
    split at admitted
    · rename_i left one right two yesAdmitted noAdmitted
      simp only [Option.some.injEq, Prod.mk.injEq] at admitted
      obtain ⟨rfl, rfl⟩ := admitted
      simp only [execute] at ran
      split_ifs at ran with isOne isZero
      · obtain ⟨oneFalse, inv₁, regions₁, frame₁⟩ :=
          ihYes locked typing left one yesAdmitted state inv valid after ran
        subst oneFalse
        refine ⟨by simp, ?_, regions₁, frame₁⟩
        cases two
        · simpa using (inv_join_left inv₁ : Inv (joinTyping left right) after)
        · simpa using inv₁
      · obtain ⟨twoFalse, inv₂, regions₂, frame₂⟩ :=
          ihNo locked typing right two noAdmitted state inv valid after ran
        subst twoFalse
        refine ⟨by simp, ?_, regions₂, frame₂⟩
        cases one
        · simpa using (inv_join_right inv₂ : Inv (joinTyping left right) after)
        · simpa using inv₂
      · cases ran
    · cases admitted
  | counted index bound cap body ih =>
    intro locked typing output returns admitted state inv valid after ran
    simp only [admitStmt, refuse_eq_some] at admitted
    obtain ⟨_, admitted⟩ := admitted
    obtain ⟨invariant, found, same⟩ := Option.map_eq_some_iff.mp admitted
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    obtain ⟨widen, bodyOutput, bodyReturns, bodyAdmitted, closes⟩ := fixpoint_sound rounds _ _ found
    have free := fixpoint_free index rounds _ _ found (.inl (by simp))
    simp only [execute] at ran
    split_ifs at ran
    · cases ran
    · refine ⟨rfl, ?_⟩
      refine loop_sound index none free ?_ _ _ (widen _ (inv_write inv index .u64 0 True.intro))
        valid after ran
      intro current currentInv currentValid next bodyRan
      obtain ⟨returnsFalse, outInv, regions, frame⟩ :=
        ih _ invariant bodyOutput bodyReturns bodyAdmitted current currentInv currentValid next bodyRan
      rcases closes with closes | closes
      · rw [returnsFalse] at closes
        cases closes
      · exact ⟨closes next outInv, regions, frame⟩
  | early index bound continuation cap body ih =>
    intro locked typing output returns admitted state inv valid after ran
    simp only [admitStmt, refuse_eq_some] at admitted
    obtain ⟨_, admitted⟩ := admitted
    split at admitted
    · rename_i invariant found
      simp only [accept_eq_some, Prod.mk.injEq] at admitted
      obtain ⟨_, rfl, rfl⟩ := admitted
      obtain ⟨widen, bodyOutput, bodyReturns, bodyAdmitted, closes⟩ := fixpoint_sound rounds _ _ found
      have free := fixpoint_free index rounds _ _ found (.inl (by simp))
      simp only [execute] at ran
      split_ifs at ran
      · cases ran
      · refine ⟨rfl, ?_⟩
        refine loop_sound index (some continuation) free ?_ _ _
          (widen _ (inv_write inv index .u64 0 True.intro)) valid after ran
        intro current currentInv currentValid next bodyRan
        obtain ⟨returnsFalse, outInv, regions, frame⟩ :=
          ih _ invariant bodyOutput bodyReturns bodyAdmitted current currentInv currentValid next bodyRan
        rcases closes with closes | closes
        · rw [returnsFalse] at closes
          cases closes
        · exact ⟨closes next outInv, regions, frame⟩
    · cases admitted
  | ret outcome source =>
    intro locked typing output returns admitted state inv valid after ran
    cases ran
  | fund units =>
    intro locked typing output returns admitted state inv valid after ran
    simp only [admitStmt, refuse_eq_some, Option.some.injEq, Prod.mk.injEq] at admitted
    obtain ⟨_, rfl, rfl⟩ := admitted
    simp only [execute, fund] at ran
    split_ifs at ran
    · cases ran
    · cases ran
      exact ⟨rfl, inv, rfl, rfl⟩

/-! ## Programs -/

/-- The entry typing: `v0` is the frame and has no value type; the other
declared entry registers have their declared types. -/
def entryTyping (program : Program) : Typing := fun register =>
  if register = 0 then none else
  match program.entry.find? (fun entry => entry.register = register) with
  | some entry =>
      match entry.ty with
      | .pointer => some (.pointer entry.region)
      | ty => valueType ty
  | none => none

/-- Only `v0` to `v5` are initialized on entry, each with a value type or a
pointer into a declared region. -/
def entryAdmitted (program : Program) : Bool :=
  program.entry.all fun entry =>
    decide (entry.register.val ≤ 5) &&
      match entry.ty with
      | .pointer => declared program.regions entry.region || decide (entry.register = 0)
      | .uninit => false
      | _ => true

/-- An admitted program: admitted entry, body admitted with `v0` locked, and a
return on every path. -/
def admitProgram (program : Program) : Bool :=
  entryAdmitted program &&
    match admitStmt program.regions [0] (entryTyping program) program.body with
    | some (_, true) => true
    | _ => false

/-- **An admitted program returns.** Started in a state satisfying its entry
typing whose frame records its capabilities, its run ends with a return or a
failure; it never falls off the end. -/
theorem program_returns (program : Program) (admitted : admitProgram program = true) (state : State)
    (entry : Inv (entryTyping program) state) (valid : Valid state) :
    ∃ status payload after, execute state program.body = .returned status payload after := by
  simp only [admitProgram, Bool.and_eq_true] at admitted
  obtain ⟨_, body⟩ := admitted
  split at body
  · rename_i output found
    cases ran : execute state program.body with
    | continuing after =>
      obtain ⟨contradiction, _⟩ :=
        admitStmt_sound program.regions program.body [0] _ output true found state entry valid after ran
      cases contradiction
    | returned status payload after => exact ⟨status, payload, after, rfl⟩
  · cases body

/-! ## Admission of composite statements -/

theorem admitStmt_instruction {decls : List RegionDecl} {locked : List Reg} {typing next : Typing}
    {code : Instr} (admitted : admitInstr decls locked typing code = some next) :
    admitStmt decls locked typing (.instruction code) = some (next, false) := by
  simp only [admitStmt, admitted, Option.map_some]

theorem admitStmt_seq {decls : List RegionDecl} {locked : List Reg} {typing middle output : Typing}
    {first second : Stmt} {one two : Bool}
    (admitFirst : admitStmt decls locked typing first = some (middle, one))
    (admitSecond : admitStmt decls locked middle second = some (output, two)) :
    admitStmt decls locked typing (.seq first second) = some (output, one || two) := by
  simp only [admitStmt, admitFirst, admitSecond]

/-- A statement admitted as a fragment that falls through: admitted with `v0` locked, not as
always returning. -/
def Admits (decls : List RegionDecl) (typing : Typing) (statement : Stmt) : Prop :=
  ∃ output, admitStmt decls [0] typing statement = some (output, false)

/-- The executable form of `Admits`. -/
def admits (decls : List RegionDecl) (typing : Typing) (statement : Stmt) : Bool :=
  match admitStmt decls [0] typing statement with
  | some (_, false) => true
  | _ => false

theorem admits_iff (decls : List RegionDecl) (typing : Typing) (statement : Stmt) :
    admits decls typing statement = true ↔ Admits decls typing statement := by
  unfold admits Admits
  constructor
  · intro accepted
    split at accepted
    · rename_i output found
      exact ⟨output, found⟩
    · cases accepted
  · rintro ⟨output, found⟩
    rw [found]

/-! ## Discharged premises -/

/-- A BOOL register holds a Boolean word: the premise of `WordExecution.branch_bool`. -/
theorem branch_boolean {typing : Typing} {state : State} (inv : Inv typing state) {condition : Reg}
    (typed : typing condition = some .boolean) : ∃ flag, state.registers condition = booleanWord flag := by
  rcases inv condition .boolean typed with zero | one
  · exact ⟨false, zero⟩
  · exact ⟨true, one⟩

/-- A `PTR(r)` register lies in region `r`: the pointer bounds of `WordExecution.Access`. -/
theorem pointer_in_region {typing : Typing} {state : State} (inv : Inv typing state) {base : Reg}
    {region : Region} (typed : typing base = some (.pointer region)) :
    (state.regions region).base.toNat ≤ (state.registers base).toNat ∧
      (state.registers base).toNat ≤ (state.regions region).base.toNat + (state.regions region).length.toNat :=
  inv base _ typed

namespace Controls

/-- Region 0 read-write, region 1 read-only. -/
def decls : List RegionDecl := [⟨.readWrite, 8#32, 8#32⟩, ⟨.readOnly, 8#32, 8#32⟩]

/-- The bound in `v2`, a pointer to region 0 in `v3`, a pointer to region 1 in `v4`. -/
def entry : Typing := fun register =>
  if register = 2 then some .u64 else if register = 3 then some (.pointer 0) else
  if register = 4 then some (.pointer 1) else none

/-- A loop body writing its locked index is refused; writing another register is admitted. -/
theorem locked_index_refused :
    (admitStmt decls [0] entry (.counted 1 2 4#32 (.instruction (.immediate .u64 1 5)))).isNone = true ∧
      (admitStmt decls [0] entry (.counted 1 2 4#32 (.instruction (.immediate .u64 5 5)))).isSome = true := by
  decide

/-- A loop moving a region-1 pointer into `v3` leaves `v3` a plain word after the
loop, so a load through `v3` as region 0's pointer is refused; with the move
going elsewhere the load is admitted. -/
theorem region_leak_refused :
    (admitStmt decls [0] entry (.seq (.counted 1 2 4#32 (.instruction (.move .pointer 3 4)))
      (.instruction (.load .u64 .word64 0 5 3 0)))).isNone = true ∧
    (admitStmt decls [0] entry (.seq (.counted 1 2 4#32 (.instruction (.move .pointer 6 4)))
      (.instruction (.load .u64 .word64 0 5 3 0)))).isSome = true := by
  decide

/-- A BOOL sum is refused; a BOOL exclusive-or is admitted. -/
theorem boolean_sum_refused :
    (admitInstr decls [0] (fun register => if register = 1 ∨ register = 2 then some .boolean else none)
      (.binary .add .boolean 3 1 2)).isNone = true ∧
    (admitInstr decls [0] (fun register => if register = 1 ∨ register = 2 then some .boolean else none)
      (.binary .bxor .boolean 3 1 2)).isSome = true := by
  decide

/-- The frame is not a value: returning `v0` or moving it is refused, and `v0`
is never written. -/
theorem frame_not_a_value :
    (admitStmt decls [0] entry (.ret .completed 0)).isNone = true ∧
      (admitStmt decls [0] entry (.seq (.instruction (.move .u64 1 0)) (.ret .completed 1))).isNone = true ∧
      (admitStmt decls [0] entry (.instruction (.immediate .u64 0 1))).isNone = true := by
  decide

/-- One- and four-byte accesses are admitted under the rules of eight-byte ones:
a four-byte I32S load and a one-byte store through region 0's pointer. -/
theorem narrow_accesses_admitted :
    (admitInstr decls [0] entry (.load .i32s .word32 0 5 3 4)).isSome = true ∧
      (admitInstr decls [0] entry (.store .byte 0 3 7 2)).isSome = true := by
  decide

/-- A pointer of region 1 is refused as the base of a store to region 1, which
is read-only, and admitted as the base of a load from it. -/
theorem read_only_store_refused :
    (admitInstr decls [0] entry (.store .word64 1 4 0 2)).isNone = true ∧
      (admitInstr decls [0] entry (.load .u64 .word64 1 5 4 0)).isSome = true := by
  decide

end Controls

end Mettapedia.Machines.TIsa.TypeAdmission
