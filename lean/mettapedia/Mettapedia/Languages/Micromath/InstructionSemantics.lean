module

public import Mettapedia.Languages.Micromath.ModelExtension

/-!
# Micromath proof instructions over reusable theorem slots

Inference reads the old slot table before writing the destination. Slots initially
contain the zero tuple, a projection theorem. An opaque symbol can be interpreted
by any binary operation; a defined symbol is interpreted by superposition. This
models the logical instructions with natural-number indices and successful storage.
Raw axiom injection, checkpoint I/O, allocation failure and word overflow are at the
implementation boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.InstructionSemantics

open ModelExtension
universe u

structure State where
  frontier : Nat
  slot : Nat → Claim

def initial : State := ⟨1, fun _ => projectionFirst 0 0⟩

inductive Inference where
  | proj1 (x y : Symbol)
  | proj2 (x y : Symbol)
  | refl (a : Symbol)
  | subst1 (main left right result : Nat)
  | subst2 (main left right result : Nat)

def Inference.result (op : Inference) (slot : Nat → Claim) : Option Claim :=
  match op with
  | .proj1 x y => some (projectionFirst x y)
  | .proj2 x y => some (projectionSecond x y)
  | .refl a => some (reflexivity a)
  | .subst1 i j k l => substitute1? (slot i) (slot j) (slot k) (slot l)
  | .subst2 i j k l => substitute2? (slot i) (slot j) (slot k) (slot l)

theorem Inference.derives {op : Inference} {slot : Nat → Claim} {c : Claim}
    (ok : op.result slot = some c) : Derives (Set.range slot) c := by
  have known (i : Nat) : Derives (Set.range slot) (slot i) := .assumption ⟨i,rfl⟩
  cases op with
  | proj1 x y => cases Option.some.inj ok; exact .projectionFirst _ _
  | proj2 x y => cases Option.some.inj ok; exact .projectionSecond _ _
  | refl a => cases Option.some.inj ok; exact .reflexivity _
  | subst1 i j k l => exact .substitute1 (known i) (known j) (known k) (known l) ok
  | subst2 i j k l => exact .substitute2 (known i) (known j) (known k) (known l) ok

inductive Instruction where
  | infer (op : Inference) (dest : Nat)
  | opaque
  | define (f x y : Symbol) (dest : Nat)

def step (s : State) : Instruction → Option State
  | .infer op dest => (op.result s.slot).map fun c => {s with slot := Function.update s.slot dest c}
  | .opaque => some {s with frontier := s.frontier + 1}
  | .define f x y dest =>
    if f ≤ s.frontier ∧ x ≤ s.frontier ∧ y ≤ s.frontier then
      some ⟨s.frontier + 1, Function.update s.slot dest (definition s.frontier f x y)⟩
    else none

/-- All claims hold uniformly for every interpretation of not-yet-issued names. -/
structure Valid {D : Type u} (s : State) (base : Assignment D) : Prop where
  allocated : 1 ≤ s.frontier
  projections : Projects base
  slots : UniformlyValid s.frontier base (Set.range s.slot)

theorem initial_valid {D : Type u} {base : Assignment D} (proj : Projects base) :
    Valid initial base := by
  refine ⟨by decide, proj, ?_⟩
  rintro _ ⟨_,rfl⟩ candidate agrees
  exact projectionFirst_holds _ (projects_of_agrees _ _ _ proj (by decide : 1 ≤ 1) agrees) _ _

private theorem update_slots {D : Type u} {frontier : Nat} {base : Assignment D}
    {slot : Nat → Claim} {c : Claim} (valid : UniformlyValid frontier base (Set.range slot))
    (fresh : Forces frontier base c) (dest : Nat) :
    UniformlyValid frontier base (Set.range (Function.update slot dest c)) := by
  rintro _ ⟨i,rfl⟩
  by_cases e : i = dest
  · subst i; simpa using fresh
  · simpa [Function.update_of_ne e] using valid _ ⟨i,rfl⟩

/-- The selected interpretation of an opaque symbol matters only at its allocation. -/
def nextAssignment {D : Type u} (s : State) (base : Assignment D)
    (choice : BinaryOperation D) : Instruction → Assignment D
  | .infer _ _ => base
  | .opaque => update s.frontier base choice
  | .define f x y _ => ModelExtension.define s.frontier base f x y

theorem step_extends {D : Type u} {s t : State} {base : Assignment D} (v : Valid s base)
    (choice : BinaryOperation D) {op : Instruction} (ok : step s op = some t) :
    s.frontier ≤ t.frontier ∧ AgreesThrough s.frontier base (nextAssignment s base choice op) ∧
      Valid t (nextAssignment s base choice op) := by
  cases op with
  | infer inference dest =>
    cases h : inference.result s.slot with
    | none => simp [step,h] at ok
    | some c =>
      simp [step,h] at ok
      subst t
      refine ⟨le_rfl, fun _ _ => rfl, v.allocated, v.projections, update_slots v.slots ?_ dest⟩
      exact derivation_forced _ _ v.projections v.allocated _ v.slots c (Inference.derives h)
  | «opaque» =>
    cases Option.some.inj ok
    have old := update_old s.frontier base choice
    refine ⟨Nat.le_succ _, old, Nat.le_succ_of_le v.allocated, ?_,
      allocate_preserves _ base choice _ v.slots⟩
    exact projects_of_agrees _ _ _ v.projections v.allocated old
  | define f x y dest =>
    by_cases h : f ≤ s.frontier ∧ x ≤ s.frontier ∧ y ≤ s.frontier
    · simp [step,h] at ok
      subst t
      have old := update_old s.frontier base (superpose (base f) (base x) (base y))
      refine ⟨Nat.le_succ _, old, Nat.le_succ_of_le v.allocated,
        projects_of_agrees _ _ _ v.projections v.allocated old, ?_⟩
      exact update_slots (allocate_preserves _ _ _ _ v.slots)
        (definition_forced _ _ _ _ _ h.1 h.2.1 h.2.2) dest
    · simp [step,h] at ok

/-- Any finite mixed instruction stream preserves *each* initial model on its old symbols.
The choices for successive opaque allocations can be prescribed by issued symbol. -/
theorem run_extends {D : Type u} (choices : Symbol → BinaryOperation D) (ops : List Instruction)
    {s t : State} {base : Assignment D} (v : Valid s base) (ok : ops.foldlM step s = some t) :
    ∃ final : Assignment D, AgreesThrough s.frontier base final ∧ Valid t final := by
  induction ops generalizing s base with
  | nil =>
    cases Option.some.inj ok
    exact ⟨base, fun _ _ => rfl, v⟩
  | cons op rest ih =>
    cases h : step s op with
    | none => simp [List.foldlM,h] at ok
    | some m =>
      have tail : rest.foldlM step m = some t := by simpa [List.foldlM,h] using ok
      obtain ⟨grows, old, val⟩ := step_extends v (choices (s.frontier + 1)) h
      obtain ⟨final, agrees, valid⟩ := ih val tail
      exact ⟨final, fun i hi => (agrees i (hi.trans grows)).trans (old i hi), valid⟩

/-- A forward reference in a projection is legitimate. A definition with a forward
operand at the same frontier is refused. -/
theorem allocation_boundary :
    (step initial (.infer (.proj1 9 2) 0)).isSome = true ∧
    (step initial (.define 9 0 1 0)).isNone = true := by decide

/-- The second substitution reads its main premise and writes back to that same
slot. The two unissued symbols used by the projection instructions are legal. -/
theorem substitution_overwrite :
    (([.infer (.proj1 1 0) 0, .infer (.proj2 17 19) 1, .infer (.proj1 17 19) 2,
       .infer (.subst1 0 1 2 1) 3, .infer (.subst2 0 1 2 3) 0] : List Instruction).foldlM
       step initial).map (fun s => s.slot 0) = some (projectionSecond 17 19) := by decide

end Mettapedia.Languages.Micromath.InstructionSemantics
