module

public import Mettapedia.GSLT.Memo.Admission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.Counter

/-!
# Admission on the tcalc step, through a lockstep reading

The tcalc step (`RuleSyntax.step`, here `Presentation.Schematic.schematicStep`) chooses fresh identities and
openings, so a state is determined only up to them. A served macro-step therefore cannot land on *the* state a
run reaches, only on a state that reads the same; that is why admission asks, of a resumption, that what is
observed from it is observed from the call (`Region.Admitted.reach`).

## Admission transfers along a lockstep reading

A **lockstep reading** of a system as another (`Lockstep`): a state reads as at most one state of the other, every
state of the other is read from some state, and each step of either is answered by a step of the other between
states that read alike. Observing a state by what it reads (`readObs`), a region admitted on the read system,
read back (`Region.readBack`: a call is a state that reads as a call; a resumption is a state that reads as the
resumption), is admitted (`readBack_admitted`). So serving a sound table over it changes no observation
(`readBack_served_results_eq`).

## A counter machine on the tcalc step

`Machines.Counter` reads the step of a counter machine's program on states that read as the bag of a
configuration (`firing_of_step`, `step_of_firing`). With `readsAs_unique` this is a lockstep reading
(`counterLockstep`).

The program `0: dec r0 (1, 2); 1: inc r1 → 0; 2: inc r2 → 3; 3: halt` moves register 0 into register 1, then
increments register 2. **The region**: configurations at label 0, keyed by registers 0 and 1, which are all the
loop reads; register 2 and the instructions after the loop are its context. Its answer is registers 0 and 1 at
label 2 (`loop_admitted`). On the tcalc step the region is admitted (`tcalc_loop_admitted`), and a sound table
changes no configuration observed at the end (`tcalc_served_results_eq`). From a state reading `(0; 2, 1, 5)`,
served the entry `(2, 1) ↦ {(0, 3)}`, the run ends reading `(3; 0, 3, 6)`, as the program's does
(`tcalc_served_example`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Memo.TCalcAdmission

open Relation

universe u v uK uA

/-! ## Transfer along a lockstep reading -/

section Transfer

variable {S : Type u} {M : Type v}

/-- **A lockstep reading** of `S` as `M`. -/
structure Lockstep (stepS : S → S → Prop) (stepM : M → M → Prop) (Reads : S → M → Prop) : Prop where
  unique : ∀ {s m m'}, Reads s m → Reads s m' → m = m'
  onto : ∀ m, ∃ s, Reads s m
  forward : ∀ {s m m'}, Reads s m → stepM m m' → ∃ s', stepS s s' ∧ Reads s' m'
  backward : ∀ {s m s'}, Reads s m → stepS s s' → ∃ m', stepM m m' ∧ Reads s' m'

/-- A state with no step. -/
def Stuck {X : Type*} (step : X → X → Prop) (x : X) : Prop := ∀ y, ¬ step x y

/-- **Observe a state by what it reads.** -/
def readObs (Reads : S → M → Prop) (s : S) : Set M := {m | Reads s m}

variable {stepS : S → S → Prop} {stepM : M → M → Prop} {Reads : S → M → Prop}

theorem Lockstep.stepsIn_forward (L : Lockstep stepS stepM Reads) :
    ∀ {n : ℕ} {s : S} {m m' : M}, Reads s m → StepsIn stepM n m m' → ∃ s', StepsIn stepS n s s' ∧ Reads s' m'
  | _, s, _, _, reads, .refl _ => ⟨s, .refl _, reads⟩
  | _, _, _, _, reads, .head first rest => by
      obtain ⟨s₁, stepped, reads₁⟩ := L.forward reads first
      obtain ⟨s', steps, reads'⟩ := L.stepsIn_forward reads₁ rest
      exact ⟨s', .head stepped steps, reads'⟩

theorem Lockstep.stepsIn_backward (L : Lockstep stepS stepM Reads) :
    ∀ {n : ℕ} {s s' : S} {m : M}, Reads s m → StepsIn stepS n s s' → ∃ m', StepsIn stepM n m m' ∧ Reads s' m'
  | _, _, _, m, reads, .refl _ => ⟨m, .refl _, reads⟩
  | _, _, _, _, reads, .head first rest => by
      obtain ⟨m₁, stepped, reads₁⟩ := L.backward reads first
      obtain ⟨m', steps, reads'⟩ := L.stepsIn_backward reads₁ rest
      exact ⟨m', .head stepped steps, reads'⟩

theorem Lockstep.stuck_iff (L : Lockstep stepS stepM Reads) {s : S} {m : M} (reads : Reads s m) :
    Stuck stepS s ↔ Stuck stepM m := by
  constructor
  · intro stuck m' stepped
    obtain ⟨s', stepped', -⟩ := L.forward reads stepped
    exact stuck s' stepped'
  · intro stuck s' stepped
    obtain ⟨m', stepped', -⟩ := L.backward reads stepped
    exact stuck m' stepped'

theorem Lockstep.readObs_eq (L : Lockstep stepS stepM Reads) {s : S} {m : M} (reads : Reads s m) :
    readObs Reads s = {m} := by
  ext x
  exact ⟨fun h => L.unique h reads, fun h => h ▸ reads⟩

/-- **What a reading state observes at the end is what the read state completes with.** -/
theorem Lockstep.mem_results_iff (L : Lockstep stepS stepM Reads) {s : S} {m : M} (reads : Reads s m) (o : M) :
    {o} ∈ results stepS (Stuck stepS) (readObs Reads) s ↔ o ∈ results stepM (Stuck stepM) id m := by
  constructor
  · rintro ⟨r, path, stuck, same⟩
    obtain ⟨n, steps⟩ := StepsIn.exists_of_reflTransGen path
    obtain ⟨r', steps', reads'⟩ := L.stepsIn_backward reads steps
    rw [L.readObs_eq reads'] at same
    exact ⟨r', steps'.reflTransGen, (L.stuck_iff reads').mp stuck, (Set.singleton_eq_singleton_iff.mp same)⟩
  · rintro ⟨r, path, stuck, rfl⟩
    obtain ⟨n, steps⟩ := StepsIn.exists_of_reflTransGen path
    obtain ⟨r', steps', reads'⟩ := L.stepsIn_forward reads steps
    exact ⟨r', steps'.reflTransGen, (L.stuck_iff reads').mpr stuck, L.readObs_eq reads'⟩

variable [Nonempty S] [Nonempty M]

/-- The state of `M` a state reads as, when it reads as one. -/
noncomputable def readOf (Reads : S → M → Prop) (s : S) : M := Classical.epsilon (Reads s)

/-- A state that reads as a given state of `M`. -/
noncomputable def stateOf (Reads : S → M → Prop) (m : M) : S := Classical.epsilon fun s => Reads s m

omit [Nonempty M] in
theorem Lockstep.reads_stateOf (L : Lockstep stepS stepM Reads) (m : M) : Reads (stateOf Reads m) m :=
  Classical.epsilon_spec (L.onto m)

omit [Nonempty S] in
theorem Lockstep.readOf_eq (L : Lockstep stepS stepM Reads) {s : S} {m : M} (reads : Reads s m) :
    readOf Reads s = m :=
  L.unique (Classical.epsilon_spec ⟨m, reads⟩) reads

/-- **A region read back**: a call is a state that reads as a call, keyed by what it reads; a resumption is a state
that reads as the resumption. -/
noncomputable def Region.readBack {K : Type uK} {A : Type uA} (ρ : Region M K A) (Reads : S → M → Prop) :
    Region S K A where
  IsCall s := ∃ m, Reads s m ∧ ρ.IsCall m
  key s := ρ.key (readOf Reads s)
  resume s a := stateOf Reads (ρ.resume (readOf Reads s) a)

/-- **Admission transfers along a lockstep reading.** -/
theorem readBack_admitted {K : Type uK} {A : Type uA} (L : Lockstep stepS stepM Reads) {ρ : Region M K A}
    {F : K → Set A} (admitted : ρ.Admitted stepM (Stuck stepM) id F) :
    (Region.readBack ρ Reads).Admitted stepS (Stuck stepS) (readObs Reads) F := by
  constructor
  · rintro s ⟨m, reads, call⟩ a member O ⟨r, path, stuck, rfl⟩
    have key : (Region.readBack ρ Reads).key s = ρ.key m := by
      show ρ.key (readOf Reads s) = _; rw [L.readOf_eq reads]
    rw [key] at member
    have resumed : Reads ((Region.readBack ρ Reads).resume s a) (ρ.resume m a) := by
      show Reads (stateOf Reads (ρ.resume (readOf Reads s) a)) _
      rw [L.readOf_eq reads]; exact L.reads_stateOf _
    obtain ⟨n, steps⟩ := StepsIn.exists_of_reflTransGen path
    obtain ⟨rM, stepsM, readsR⟩ := L.stepsIn_backward resumed steps
    have reached : rM ∈ results stepM (Stuck stepM) id m :=
      admitted.reach m call a member ⟨rM, stepsM.reflTransGen, (L.stuck_iff readsR).mp stuck, rfl⟩
    have := (L.mem_results_iff reads rM).mpr reached
    rwa [L.readObs_eq readsR]
  · rintro n s r ⟨m, reads, call⟩ steps stuck
    obtain ⟨rM, stepsM, readsR⟩ := L.stepsIn_backward reads steps
    obtain ⟨a, member, k, shorter, rM', stepsM', stuckM', same⟩ :=
      admitted.factor n m rM call stepsM ((L.stuck_iff readsR).mp stuck)
    have resumed : Reads ((Region.readBack ρ Reads).resume s a) (ρ.resume m a) := by
      show Reads (stateOf Reads (ρ.resume (readOf Reads s) a)) _
      rw [L.readOf_eq reads]; exact L.reads_stateOf _
    obtain ⟨r', steps', reads'⟩ := L.stepsIn_forward resumed stepsM'
    have key : (Region.readBack ρ Reads).key s = ρ.key m := by
      show ρ.key (readOf Reads s) = _; rw [L.readOf_eq reads]
    refine ⟨a, key ▸ member, k, shorter, r', steps', (L.stuck_iff reads').mpr stuckM', ?_⟩
    rw [L.readObs_eq reads', L.readObs_eq readsR]
    exact congrArg _ same

/-- **Serving a sound table over a region read back changes no observation.** -/
theorem readBack_served_results_eq {K : Type uK} {A : Type uA} (L : Lockstep stepS stepM Reads)
    {ρ : Region M K A} {F : K → Set A} (admitted : ρ.Admitted stepM (Stuck stepM) id F)
    {memo : K → Option (Set A)} (sound : Region.SoundTable memo F) (s : S) :
    results ((Region.readBack ρ Reads).served stepS memo) (Stuck stepS) (readObs Reads) s =
      results stepS (Stuck stepS) (readObs Reads) s :=
  Region.served_results_eq _ stepS _ _ (readBack_admitted L admitted) sound s

end Transfer

/-! ## Deterministic systems -/

/-- **A deterministic computation is a prefix of every computation to a stuck state.** -/
theorem StepsIn.prefix_of_deterministic {S : Type u} {step : S → S → Prop}
    (det : ∀ p q q', step p q → step p q' → q = q') :
    ∀ {k : ℕ} {p q : S}, StepsIn step k p q → ∀ {n : ℕ} {r : S}, StepsIn step n p r → Stuck step r →
      k ≤ n ∧ StepsIn step (n - k) q r
  | _, _, _, .refl _, n, _, steps, _ => ⟨Nat.zero_le n, by simpa using steps⟩
  | _, _, _, .head first rest, 0, _, steps, stuck => by
      cases steps.zero_eq
      exact absurd first (stuck _)
  | _, _, _, .head first rest, n + 1, _, steps, stuck => by
      obtain ⟨q', first', rest'⟩ := steps.succ_inv
      cases det _ _ _ first first'
      obtain ⟨le, suffix⟩ := StepsIn.prefix_of_deterministic (step := step) det rest rest' stuck
      exact ⟨by omega, by simpa [Nat.add_sub_add_right] using suffix⟩

/-! ## The counter machine on the tcalc step -/

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Machines (ReadsBag readsBag_iff exists_reads)
open RuleSyntax.Machines.Counter
open RuleSyntax.Presentation.Schematic (SState schematicStep readsAs_unique)
open LogicOverTheStep.StepSpan (Succ)

/-- **The bag of a configuration determines it.** -/
theorem bagOf_injective {k : ℕ} {c c' : Config k} (same : bagOf c = bagOf c') : c = c' := by
  have label : c.label = c'.label :=
    label_of_ctl_mem (same ▸ Multiset.mem_cons_self (ctl c.label) _)
  have registers : ∀ j, c.registers j = c'.registers j := by
    intro j
    have inside : reg j (num (c.registers j)) ∈ bagOf c' := by
      rw [← same]
      exact Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨j, Finset.mem_univ_val j, rfl⟩)
    exact num_injective (value_of_reg_mem inside)
  cases c; cases c'
  simp only at label registers
  subst label
  congr
  funext j
  exact registers j

/-- A tcalc state reads as a configuration when it reads as its bag. -/
def ReadsConfig {k : ℕ} (s : SState ℕ) (c : Config k) : Prop := ReadsBag s (bagOf c)

/-- The tcalc step of a counter machine's program. -/
abbrev tstep {k : ℕ} (program : List (Instruction k)) : SState ℕ → SState ℕ → Prop :=
  Succ (schematicStep ℕ (counterRules program)).toStep

/-- **The tcalc step reads a counter machine in lockstep.** -/
theorem counterLockstep {k : ℕ} (program : List (Instruction k)) :
    Lockstep (tstep program) (Steps program) ReadsConfig where
  unique {s c c'} first second := by
    obtain ⟨solvable, readsFirst⟩ := readsBag_iff.mp first
    obtain ⟨-, readsSecond⟩ := readsBag_iff.mp second
    exact bagOf_injective (readsAs_unique solvable readsFirst readsSecond)
  onto c := exists_reads (bagOf c)
  forward {s c c'} reads stepped := by
    obtain ⟨g, admitted, reads'⟩ := firing_of_step program reads stepped
    exact ⟨_, ⟨g, admitted, rfl⟩, reads'⟩
  backward {s c s'} reads stepped := by
    obtain ⟨g, admitted, rfl⟩ := stepped
    obtain ⟨c', stepped', reads'⟩ := step_of_firing program reads g admitted
    exact ⟨c', stepped', reads'⟩

/-! ## The loop as a region -/

/-- `0: dec r0 (1, 2); 1: inc r1 → 0; 2: inc r2 → 3; 3: halt`. -/
def program : List (Instruction 3) := [.dec 0 1 2, .inc 1 0, .inc 2 3, .halt]

/-- Resume a configuration at label 2, with registers 0 and 1 set to the answer. -/
def resumeAt (c : Config 3) (answer : ℕ × ℕ) : Config 3 :=
  ⟨2, fun j => if j = 0 then answer.1 else if j = 1 then answer.2 else c.registers j⟩

/-- **The loop's region**: configurations at label 0, keyed by registers 0 and 1. -/
def loopRegion : Region (Config 3) (ℕ × ℕ) (ℕ × ℕ) :=
  ⟨fun c => c.label = 0, fun c => (c.registers 0, c.registers 1), resumeAt⟩

/-- Its answers: register 0 emptied into register 1. -/
def loopAnswers (key : ℕ × ℕ) : Set (ℕ × ℕ) := {(0, key.1 + key.2)}

/-- **The loop runs**: from label 0 it reaches label 2 with register 0 moved into register 1. -/
theorem loop_runs : ∀ (a : ℕ) (regs : Fin 3 → ℕ), regs 0 = a →
    ReflTransGen (Steps program) ⟨0, regs⟩ (resumeAt ⟨0, regs⟩ (0, regs 0 + regs 1))
  | 0, regs, zero => by
      refine .single ?_
      have target : resumeAt ⟨0, regs⟩ (0, regs 0 + regs 1) = ⟨2, regs⟩ := by
        simp only [resumeAt, zero, Nat.zero_add, Config.mk.injEq, true_and]
        funext j
        fin_cases j <;> simp [zero]
      rw [target]
      exact .decZero ⟨0, regs⟩ 0 1 2 rfl zero
  | a + 1, regs, succ => by
      let regs₁ : Fin 3 → ℕ := Function.update regs 0 a
      let regs₂ : Fin 3 → ℕ := Function.update regs₁ 1 (regs₁ 1 + 1)
      have first : Steps program ⟨0, regs⟩ ⟨1, regs₁⟩ := .decSucc ⟨0, regs⟩ 0 1 2 a rfl succ
      have second : Steps program ⟨1, regs₁⟩ ⟨0, regs₂⟩ := .inc ⟨1, regs₁⟩ 1 0 rfl
      have zero₂ : regs₂ 0 = a := by simp [regs₂, regs₁]
      have rest := loop_runs a regs₂ zero₂
      have target : resumeAt ⟨0, regs₂⟩ (0, regs₂ 0 + regs₂ 1) = resumeAt ⟨0, regs⟩ (0, regs 0 + regs 1) := by
        simp only [resumeAt, Config.mk.injEq, true_and]
        funext j
        fin_cases j <;> simp [regs₂, regs₁, succ]; omega
      rw [target] at rest
      exact .head first (.head second rest)

/-- **The loop's region is admitted** on the machine. -/
theorem loop_admitted : loopRegion.Admitted (Steps program) (Stuck (Steps program)) id loopAnswers := by
  have reach : ∀ c : Config 3, c.label = 0 →
      ReflTransGen (Steps program) c (resumeAt c (0, c.registers 0 + c.registers 1)) := by
    rintro ⟨label, regs⟩ (rfl : label = 0)
    exact loop_runs (regs 0) regs rfl
  refine Region.Admitted.of_reachable _ _ _ _ ?_ ?_
  · intro c call answer member
    have same : answer = (0, c.registers 0 + c.registers 1) := member
    subst same
    exact reach c call
  · intro n c r call steps stuck
    obtain ⟨k, run⟩ := StepsIn.exists_of_reflTransGen (reach c call)
    have positive : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | positive
      · have label := congrArg Config.label run.zero_eq
        have call' : c.label = 0 := call
        simp only [resumeAt] at label
        omega
      · exact positive
    obtain ⟨le, suffix⟩ := StepsIn.prefix_of_deterministic (step := Steps program)
      (fun _ _ _ first second => steps_deterministic first second) run steps stuck
    exact ⟨_, rfl, n - k, by omega, r, suffix, stuck, rfl⟩

/-! ## On the tcalc step -/

instance : Nonempty (SState ℕ) := ⟨RuleSyntax.Machines.listState []⟩
instance : Nonempty (Config 3) := ⟨⟨0, fun _ => 0⟩⟩

/-- Reading a tcalc state as a configuration of the three-register machine. -/
abbrev Reads3 : SState ℕ → Config 3 → Prop := ReadsConfig

/-- **The loop's region is admitted on the tcalc step** of the program, observing the configuration a state reads. -/
theorem tcalc_loop_admitted :
    (Region.readBack loopRegion Reads3).Admitted (tstep program) (Stuck (tstep program))
      (readObs Reads3) loopAnswers :=
  readBack_admitted (counterLockstep program) loop_admitted

/-- **On the tcalc step, serving a sound table over the loop changes no configuration observed at the end.** -/
theorem tcalc_served_results_eq {memo : ℕ × ℕ → Option (Set (ℕ × ℕ))} (sound : Region.SoundTable memo loopAnswers)
    (s : SState ℕ) :
    results ((Region.readBack loopRegion Reads3).served (tstep program) memo) (Stuck (tstep program))
        (readObs Reads3) s =
      results (tstep program) (Stuck (tstep program)) (readObs Reads3) s :=
  readBack_served_results_eq (counterLockstep program) loop_admitted sound s

/-- The entry a run from `(0; 2, 1, 5)` fills. -/
def loopTable (key : ℕ × ℕ) : Option (Set (ℕ × ℕ)) := if key = (2, 1) then some {(0, 3)} else none

theorem loopTable_sound : Region.SoundTable loopTable loopAnswers := by
  intro key v found
  unfold loopTable at found
  by_cases same : key = (2, 1)
  · subst same
    simp only [↓reduceIte, Option.some.injEq] at found
    subst found
    rfl
  · simp [same] at found

/-- **The served tcalc run from a state reading `(0; 2, 1, 5)` ends reading `(3; 0, 3, 6)`**, as the program's run
does. -/
theorem tcalc_served_example (s : SState ℕ) (reads : Reads3 s (⟨0, ![2, 1, 5]⟩ : Config 3)) :
    {(⟨3, ![0, 3, 6]⟩ : Config 3)} ∈
      results ((Region.readBack loopRegion Reads3).served (tstep program) loopTable) (Stuck (tstep program))
        (readObs Reads3) s := by
  rw [tcalc_served_results_eq loopTable_sound, (counterLockstep program).mem_results_iff reads]
  have loop := loop_runs 2 ![2, 1, 5] rfl
  have after : resumeAt ⟨0, ![2, 1, 5]⟩ (0, ![2, 1, 5] 0 + ![2, 1, 5] 1) = ⟨2, ![0, 3, 5]⟩ := by
    simp only [resumeAt, Config.mk.injEq, true_and]
    funext j
    fin_cases j <;> rfl
  rw [after] at loop
  have last : Steps program ⟨2, ![0, 3, 5]⟩ ⟨3, ![0, 3, 6]⟩ := by
    have := Steps.inc (program := program) ⟨2, ![0, 3, 5]⟩ 2 3 rfl
    convert this using 2
    funext j
    fin_cases j <;> rfl
  refine ⟨_, loop.tail last, fun c' stepped => no_step_of_halt rfl stepped, rfl⟩

#print axioms Lockstep.mem_results_iff
#print axioms readBack_admitted
#print axioms readBack_served_results_eq
#print axioms StepsIn.prefix_of_deterministic
#print axioms bagOf_injective
#print axioms counterLockstep
#print axioms loop_runs
#print axioms loop_admitted
#print axioms tcalc_loop_admitted
#print axioms tcalc_served_results_eq
#print axioms tcalc_served_example

end Mettapedia.GSLT.Memo.TCalcAdmission
