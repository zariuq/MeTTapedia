module

public import Mettapedia.Machines.TIsa.StoreInstructions.Execution
public import Mettapedia.Machines.TIsa.CheckedRealizations

/-!
# Core, facets and profiles of t-ISA

**The core.** The word profile: scalar instructions, capability memory and
the checked signed operations, with structured control, FUND and RETURN. An
operation belongs to the core only if every target has a total, bounded
realization of it (`CheckedRealizations.CoreAdmissible`). Each instruction has
a class (`classOf`). The base classes are primitive; the checked class is
derived: the base core realizes its meaning at the host boundary
(`CheckedRealizations.checked_derived`), and it is kept as an instruction so
that each target can choose its realization (`standing_justified`).

**Facets.** A facet is a named extension of the core: operations with a step of
their own over the machine state, the transform store and the matches
(`StoreInstructions.EffectStep`). Program syntax over facets is the Transform
profile's syntax with the facet operations tagged by their names
(`FacetProgram`).

**Profiles.** A profile is a finite set of facet names. A program requires the
facets whose operations it uses (`requires`) and is admitted against a profile
containing them (`Admitted`). Admission is monotone in the profile and closed
under composition. The core profile is the empty set: a program is admitted
against it exactly when it is a word program (`admitted_core_iff`).

**Meaning.** A profile program runs with t-ISA's control, its core
instructions run as in the word semantics, and each facet operation runs with
its facet's step (`meaning`). The meaning of an admitted program depends only
on the steps of the profile's facets (`meaning_local`), and a word program
means the same in every profile as in the core (`meaning_core`): adding a facet
never changes the meaning of a core program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Profiles

open SourceSyntax

universe u v w

/-! ## Classes of core instructions -/

inductive Class where
  | immediate | move | binary | shift | extract | compare | select
  | address | load | loadFrame | store | checked
  deriving DecidableEq, Repr

def classOf : Instr → Class
  | .immediate .. => .immediate
  | .move .. => .move
  | .binary .. => .binary
  | .shift .. => .shift
  | .extract .. => .extract
  | .compare .. => .compare
  | .select .. => .select
  | .address .. => .address
  | .load .. => .load
  | .loadFrame .. => .loadFrame
  | .store .. => .store
  | .checked .. => .checked

/-- The standing of a core class: a primitive of the base core, or a core
operation definable from the base core. -/
inductive Standing where
  | base | derived
  deriving DecidableEq, Repr

def Class.standing : Class → Standing
  | .checked => .derived
  | _ => .base

/-- **The checked class is a derived core class.** Its operations meet the
core admission criterion on both modeled targets, and the base core realizes
their meaning at the host boundary. -/
theorem standing_justified (operation : Checked) :
    Class.checked.standing = .derived ∧ CheckedRealizations.CoreAdmissible operation ∧
      classOf (.checked operation 0 0 0) = .checked :=
  ⟨rfl, CheckedRealizations.checked_core_admissible operation, rfl⟩

/-! ## Facet programs and their requirements -/

variable {Name : Type} [DecidableEq Name] {Op : Name → Type u}

/-- Programs over named facets: the Transform profile's syntax, each extension
operation tagged by its facet. -/
abbrev FacetProgram (Op : Name → Type u) := Statement (Σ name, Op name) true

/-- The facets an instruction requires. -/
def requiresInstruction : Instruction (Σ name, Op name) true → Finset Name
  | .transform operation => {operation.1}
  | _ => ∅

/-- The facets a program requires. -/
def requires : FacetProgram Op → Finset Name
  | .skip => ∅
  | .instruction code => requiresInstruction code
  | .seq first second => requires first ∪ requires second
  | .branch _ yes no => requires yes ∪ requires no
  | .counted _ _ _ body => requires body
  | .early _ _ _ _ body => requires body
  | .ret .. => ∅
  | .fund _ => ∅

/-- A program is admitted against a profile when the profile has every facet it requires. -/
def Admitted (profile : Finset Name) (program : FacetProgram Op) : Prop :=
  requires program ⊆ profile

theorem Admitted.mono {profile larger : Finset Name} {program : FacetProgram Op}
    (admitted : Admitted profile program) (included : profile ⊆ larger) : Admitted larger program :=
  admitted.trans included

theorem admitted_seq {first second : Finset Name} {one two : FacetProgram Op}
    (left : Admitted first one) (right : Admitted second two) :
    Admitted (first ∪ second) (.seq one two) :=
  Finset.union_subset_union left right

omit [DecidableEq Name] in
theorem requiresInstruction_toStore (code : Instr) :
    requiresInstruction (Op := Op) code.toStore = ∅ := by
  cases code <;> rfl

theorem requires_toStore (program : Stmt) : requires (Op := Op) program.toStore = ∅ := by
  induction program with
  | skip => rfl
  | instruction code => exact requiresInstruction_toStore code
  | seq first second one two =>
      simp only [Statement.toStore, requires, one, two, Finset.union_empty]
  | branch condition yes no one two =>
      simp only [Statement.toStore, requires, one, two, Finset.union_empty]
  | counted index bound cap body inner => exact inner
  | early index bound continuation cap body inner => exact inner
  | ret outcome source => rfl
  | fund units => rfl

omit [DecidableEq Name] in
private theorem instruction_core (code : Instruction (Σ name, Op name) true)
    (none : requiresInstruction code = ∅) : ∃ word : Instr, code = word.toStore := by
  cases code with
  | transform operation => simp [requiresInstruction] at none
  | immediate ty dst value => exact ⟨.immediate ty dst value, rfl⟩
  | move ty dst source => exact ⟨.move ty dst source, rfl⟩
  | binary operation ty dst left right => exact ⟨.binary operation ty dst left right, rfl⟩
  | shift operation ty dst source amount => exact ⟨.shift operation ty dst source amount, rfl⟩
  | extract ty dst source low width => exact ⟨.extract ty dst source low width, rfl⟩
  | compare condition ty dst left right => exact ⟨.compare condition ty dst left right, rfl⟩
  | select ty dst condition yes no => exact ⟨.select ty dst condition yes no, rfl⟩
  | address region dst base index scale displacement =>
      exact ⟨.address region dst base index scale displacement, rfl⟩
  | load ty width region dst base displacement => exact ⟨.load ty width region dst base displacement, rfl⟩
  | loadFrame ty dst slot => exact ⟨.loadFrame ty dst slot, rfl⟩
  | store width region base displacement source =>
      exact ⟨.store width region base displacement source, rfl⟩
  | checked operation dst left right => exact ⟨.checked operation dst left right, rfl⟩

/-- **The core profile is the empty profile**: a program is admitted against no
facets exactly when it is a word program. -/
theorem admitted_core_iff (program : FacetProgram Op) :
    Admitted ∅ program ↔ ∃ word : Stmt, program = word.toStore := by
  constructor
  · intro admitted
    have none : requires program = ∅ := Finset.subset_empty.mp admitted
    induction program with
    | skip => exact ⟨.skip, rfl⟩
    | instruction code =>
        obtain ⟨word, same⟩ := instruction_core code none
        exact ⟨.instruction word, by rw [same]; rfl⟩
    | seq first second one two =>
        obtain ⟨left, right⟩ := Finset.union_eq_empty.mp none
        obtain ⟨wordOne, sameOne⟩ := one (Finset.subset_empty.mpr left) left
        obtain ⟨wordTwo, sameTwo⟩ := two (Finset.subset_empty.mpr right) right
        exact ⟨.seq wordOne wordTwo, by rw [sameOne, sameTwo]; rfl⟩
    | branch condition yes no one two =>
        obtain ⟨left, right⟩ := Finset.union_eq_empty.mp none
        obtain ⟨wordOne, sameOne⟩ := one (Finset.subset_empty.mpr left) left
        obtain ⟨wordTwo, sameTwo⟩ := two (Finset.subset_empty.mpr right) right
        exact ⟨.branch condition wordOne wordTwo, by rw [sameOne, sameTwo]; rfl⟩
    | counted index bound cap body inner =>
        obtain ⟨word, same⟩ := inner admitted none
        exact ⟨.counted index bound cap word, by rw [same]; rfl⟩
    | early index bound continuation cap body inner =>
        obtain ⟨word, same⟩ := inner admitted none
        exact ⟨.early index bound continuation cap word, by rw [same]; rfl⟩
    | ret outcome source => exact ⟨.ret outcome source, rfl⟩
    | fund units => exact ⟨.fund units, rfl⟩
  · rintro ⟨word, rfl⟩
    exact (requires_toStore word).le

/-! ## The meaning of a profile program -/

variable {V : Type v} {B : Type w}

/-- Run a facet operation with its facet's step. -/
def dispatch (steps : ∀ name, StoreInstructions.EffectStep (Op name) V B) :
    StoreInstructions.EffectStep (Σ name, Op name) V B :=
  fun state operation => steps operation.1 state operation.2

/-- The meaning of a profile program: t-ISA control and core instructions, and
each facet operation run by its facet. -/
def meaning (steps : ∀ name, StoreInstructions.EffectStep (Op name) V B)
    (state : StoreInstructions.State V B) (program : FacetProgram Op) : StoreInstructions.Flow V B :=
  StoreInstructions.executeWith (dispatch steps) state program

private theorem loop_congr (first second : StoreInstructions.State V B → StoreInstructions.Flow V B)
    (same : ∀ state, first state = second state) (index : Reg) (guard : Option Reg) (count : ℕ)
    (state : StoreInstructions.State V B) :
    StoreInstructions.loop first index guard count state =
      StoreInstructions.loop second index guard count state := by
  rw [show first = second from funext same]

/-- **Locality**: the meaning of a program admitted against a profile depends
only on the steps of the profile's facets. -/
theorem meaning_local (profile : Finset Name) (steps other : ∀ name, StoreInstructions.EffectStep (Op name) V B)
    (agree : ∀ name ∈ profile, steps name = other name) :
    ∀ (program : FacetProgram Op), Admitted profile program → ∀ state,
      meaning steps state program = meaning other state program := by
  intro program
  induction program with
  | skip => intro _ _; rfl
  | instruction code =>
      intro admitted state
      cases code with
      | transform operation =>
          have member : operation.1 ∈ profile := admitted (by simp [requires, requiresInstruction])
          simp only [meaning, StoreInstructions.executeWith, StoreInstructions.executeInstructionWith,
            Instruction.view, dispatch, agree operation.1 member]
      | _ => rfl
  | seq first second one two =>
      intro admitted state
      have left : Admitted profile first := fun name member => admitted (Finset.mem_union_left _ member)
      have right : Admitted profile second := fun name member => admitted (Finset.mem_union_right _ member)
      simp only [meaning, StoreInstructions.executeWith]
      rw [show StoreInstructions.executeWith (dispatch steps) state first =
        StoreInstructions.executeWith (dispatch other) state first from one left state]
      cases StoreInstructions.executeWith (dispatch other) state first with
      | continuing next => exact two right next
      | returned status payload next => rfl
  | branch condition yes no one two =>
      intro admitted state
      have left : Admitted profile yes := fun name member => admitted (Finset.mem_union_left _ member)
      have right : Admitted profile no := fun name member => admitted (Finset.mem_union_right _ member)
      simp only [meaning, StoreInstructions.executeWith]
      split_ifs
      · exact one left state
      · exact two right state
      · rfl
  | counted index bound cap body inner =>
      intro admitted state
      simp only [meaning, StoreInstructions.executeWith]
      split_ifs
      · rfl
      · exact loop_congr _ _ (fun next => inner admitted next) index none _ _
  | early index bound continuation cap body inner =>
      intro admitted state
      simp only [meaning, StoreInstructions.executeWith]
      split_ifs
      · rfl
      · exact loop_congr _ _ (fun next => inner admitted next) index (some continuation) _ _
  | ret outcome source => intro _ _; rfl
  | fund units => intro _ _; rfl

omit [DecidableEq Name] in
/-- **Conservativity**: a word program means in every profile what it means in
the core, leaving the store and the matches untouched. -/
theorem meaning_core (steps : ∀ name, StoreInstructions.EffectStep (Op name) V B)
    (state : StoreInstructions.State V B) (program : Stmt) :
    meaning steps state program.toStore =
      StoreInstructions.Flow.lift state (WordExecution.execute state.machine program) := by
  have same := StoreInstructions.executeWith_ofTIsa (dispatch steps) state program state.machine
  simpa [meaning] using same

/-! ## Versions: the program's profile and the target's profile

A version has two axes. The **program profile** is what a program is written against: the core
semantics and the facets it requires. The **target profile** is what a native realization may use:
the instruction set of the machine it runs on. The spellings `p0` and `p1` have stood for three
things: the earlier and the current core semantics; the emitter's baseline and BMI targets
(`TISA_PROFILE_P0`, `TISA_PROFILE_P1`, exported as `P0_BASELINE_X86_64` and `P1_BMI1_BMI2`); and,
in the header's `TISA_PROFILE_VERSION` string `t-isa-p0-v1`, the current core under the earlier
name. Here each of them is a value on its own axis (`ProgramProfile.ofExported?`,
`TargetProfile.ofExported?`). -/

/-- **The core semantics a program is written against.** -/
inductive CoreSemantics where
  /-- The earlier semantics: one fuel unit charged before every instruction, an allowance of zero
  read as unbounded, the receipt reset at entry, a BOOL load keeping the low bit of its word, and a
  loop body typed once, under the typing at its entry. -/
  | perStepFuel
  /-- The current semantics (`WordExecution`): units paid only at FUND points, every allowance read
  as a number, the caller's receipt kept, a BOOL load of a word above one refused, a loop body typed
  at its invariant, and types joined where paths meet. -/
  | fundPoints
  deriving DecidableEq, Repr

/-- **A program profile**: the core semantics, and the facets a program is admitted against. -/
structure ProgramProfile (Name : Type) where
  core : CoreSemantics
  facets : Finset Name

/-- **A target profile**: the instruction set a native realization may use. -/
inductive TargetProfile where
  /-- x86-64 without extensions beyond its baseline. -/
  | x86_64
  /-- x86-64 with BMI1 and BMI2. -/
  | x86_64Bmi
  /-- RV64I. -/
  | rv64i
  deriving DecidableEq, Repr

/-- **A version**: a program profile and a target profile, each on its own axis. -/
structure Version (Name : Type) where
  program : ProgramProfile Name
  target : TargetProfile

/-- **A program is admitted by a program profile** when the profile's core is the semantics that
`meaning` gives, the current one, and the program's facets are in the profile. A program written
against the earlier semantics is given no meaning here. -/
def ProgramProfile.Admits (profile : ProgramProfile Name) (program : FacetProgram Op) : Prop :=
  profile.core = .fundPoints ∧ Admitted profile.facets program

/-- **The current core with no facet admits exactly the word programs.** -/
theorem core_profile_admits_iff (program : FacetProgram Op) :
    (⟨.fundPoints, ∅⟩ : ProgramProfile Name).Admits program ↔ ∃ word : Stmt, program = word.toStore := by
  simp only [ProgramProfile.Admits, true_and]
  exact admitted_core_iff program

/-- **A profile of the earlier semantics admits no program.** -/
theorem earlier_admits_none (facets : Finset Name) (program : FacetProgram Op) :
    ¬ (⟨.perStepFuel, facets⟩ : ProgramProfile Name).Admits program := by
  intro admitted
  cases admitted.1

/-- The emitter's exported target names, read on the target axis. -/
def TargetProfile.ofExported? : String → Option TargetProfile
  | "P0_BASELINE_X86_64" => some .x86_64
  | "P1_BMI1_BMI2" => some .x86_64Bmi
  | _ => none

/-- The exported program-profile names, read on the program axis: the header's
`TISA_PROFILE_VERSION`, `t-isa-p0-v1`, and the image bundles' `t-isa-core-v1`. -/
def ProgramProfile.ofExported? (Name : Type) : String → Option (ProgramProfile Name)
  | "t-isa-p0-v1" => some ⟨.fundPoints, ∅⟩
  | "t-isa-core-v1" => some ⟨.fundPoints, ∅⟩
  | _ => none

omit [DecidableEq Name] in
/-- **Both exported program-profile names denote one profile**, the current core with no facet:
the `p0` of `t-isa-p0-v1` is the earlier spelling of the profile's name, not the earlier
semantics. -/
theorem exported_program_profiles :
    ProgramProfile.ofExported? Name "t-isa-p0-v1" = some ⟨.fundPoints, ∅⟩ ∧
      ProgramProfile.ofExported? Name "t-isa-core-v1" = ProgramProfile.ofExported? Name "t-isa-p0-v1" ∧
      ProgramProfile.ofExported? Name "t-isa-p1-v1" = none :=
  ⟨rfl, rfl, rfl⟩

omit [DecidableEq Name] in
/-- **The emitter's `P0` and `P1` are targets, not semantics**: baseline x86-64 and x86-64 with
BMI1 and BMI2; neither is a program-profile name. -/
theorem exported_targets :
    TargetProfile.ofExported? "P0_BASELINE_X86_64" = some .x86_64 ∧
      TargetProfile.ofExported? "P1_BMI1_BMI2" = some .x86_64Bmi ∧
      ProgramProfile.ofExported? Name "P0_BASELINE_X86_64" = none ∧
      TargetProfile.ofExported? "t-isa-p0-v1" = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end Mettapedia.Machines.TIsa.Profiles
