module

public import Mettapedia.Logic.TierZero.PresentationAmalgamation
public import Mettapedia.Languages.MM0.Kernel.BorrowedProofCursor
public import Mettapedia.Languages.MM0.Kernel.TheoryInvariant
public import Mettapedia.Languages.HOLLight.Rules
public import Mettapedia.Languages.Megalodon.BudgetIndependent
public import Mettapedia.Languages.Megalodon.AdmissionTransport
public import Mettapedia.Languages.Micromath.Checking
public import Mettapedia.Languages.Micromath.InstructionSemantics

@[expose] public section

/-!
# Four proof languages on the same tier-zero walk

The witness for a node is the native local rule witness. The right sides refer
to each source's own judgment, including its scope, selected environment or
axiom policy. For Megalodon every finite successful proof has a finite bound;
no single conversion budget is imposed on the language. Declarations change
the indices of these statements; admission of such changes is a separate law.
-/

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.NativeRulePresentations

open Mettapedia.Languages TierZero.PresentationTransport

abbrev HasWalk {J : Type} [DecidableEq J] {rules : List J → J → Prop}
    (w : RuleWitness.{0,0} rules) (goal : J) : Prop :=
  ∃ proof root, check (P := ofWitness w) [] proof root goal = true

theorem mm0 (scope : MM0.Kernel.BorrowedProofCursor.Scope) (goal : MM0.Kernel.Preterm) :
    HasWalk (MM0.Kernel.BorrowedProofCursor.interface scope) goal ↔
      MM0.Kernel.Derives scope.signature scope.definitions scope.theorems
        scope.context scope.hypotheses goal :=
  (ofWitness_accepts_iff _ _).trans (MM0.Kernel.BorrowedProofCursor.derives_iff_original _ _)

/-- A scope produced by checked MM0 admissions gives statement formation for the
actual walk's conclusion, including when it used conversion and earlier theorems. -/
theorem mm0_after_run {theory : MM0.Kernel.Theory} {batch : List MM0.Kernel.Admission}
    (admitted : MM0.Kernel.Theory.run? {} batch = some theory)
    (Γ : MM0.Kernel.Context) (H : List MM0.Kernel.Preterm)
    (formed : ∀ p ∈ H, MM0.Kernel.Preterm.IsStatement theory.sortSignature theory.termSignature Γ p)
    (goal : MM0.Kernel.Preterm)
    (walk : HasWalk (MM0.Kernel.BorrowedProofCursor.interface
      ⟨theory.termSignature, theory.definitionSignature, theory.theoremSignature, Γ, H⟩) goal) :
    MM0.Kernel.Preterm.IsStatement theory.sortSignature theory.termSignature Γ goal :=
  (MM0.Kernel.Theory.run_from_empty_wellFormed admitted).derives_statement formed ((mm0 _ goal).mp walk)

theorem holLight (policy : OpenTheory.AxiomPolicy) [DecidablePred policy] (goal : OpenTheory.Theorem) :
    HasWalk (HOLLight.ruleWitness policy) goal ↔ Derives (HOLLight.Rule policy) goal :=
  ofWitness_accepts_iff _ _

/-- For theorem objects retaining their axiom support, inclusion of HOL walks has an
exact test on the policies. An axiom must itself be a Boolean sequent with no local
hypotheses. Differences elsewhere are unobservable by these walks. -/
theorem holLight_policy_inclusion_iff (first second : OpenTheory.AxiomPolicy)
    [DecidablePred first] [DecidablePred second] :
    (∀ out, HasWalk (HOLLight.ruleWitness first) out → HasWalk (HOLLight.ruleWitness second) out) ↔
      ∀ s : OpenTheory.Sequent, s.hyp = ∅ → s.IsBool → first s → second s := by
  constructor
  · intro carry s closed typed authorized
    let out := OpenTheory.Theorem.axiomResult s typed
    have ax : OpenTheory.AxiomSemantics s out := ⟨typed, rfl, rfl, rfl⟩
    have native : Derives (HOLLight.Rule first) out :=
      .node [] out (.inr ⟨s,rfl,closed,authorized,ax⟩) (by simp)
    have translated := (holLight second out).mp (carry out ((holLight first out).mpr native))
    have valid := OpenTheory.derives_only_authorized_axioms second (HOLLight.derives_shared second translated)
    exact valid s (Finset.mem_singleton_self s)
  · intro allowed out accepted
    apply (holLight second out).mpr
    apply ((holLight first out).mp accepted).mono
    intro ps c hi
    rcases hi with inferred | ⟨s, empty, closed, ax, semantics⟩
    · exact .inl inferred
    · exact .inr ⟨s,empty,closed,allowed s closed semantics.1 ax,semantics⟩


private theorem holLight_union_rule (p q : OpenTheory.AxiomPolicy) (ps : List OpenTheory.Theorem)
    (out : OpenTheory.Theorem) :
    HOLLight.Rule (fun s => p s ∨ q s) ps out ↔ HOLLight.Rule p ps out ∨ HOLLight.Rule q ps out := by
  constructor
  · rintro (inference | ⟨s, empty, closed, a | b, valid⟩)
    · exact .inl (.inl inference)
    · exact .inl (.inr ⟨s,empty,closed,a,valid⟩)
    · exact .inr (.inr ⟨s,empty,closed,b,valid⟩)
  · rintro ((inference | ⟨s,empty,closed,a,valid⟩) | (inference | ⟨s,empty,closed,b,valid⟩))
    · exact .inl inference
    · exact .inr ⟨s,empty,closed,Or.inl a,valid⟩
    · exact .inl inference
    · exact .inr ⟨s,empty,closed,Or.inr b,valid⟩

/-- Two HOL rule families deliberately sharing all theorem judgments have exactly the
open consequences of the union axiom policy, including proofs using both policies. -/
theorem holLight_combined_policies (p q : OpenTheory.AxiomPolicy) [DecidablePred p]
    [DecidablePred q] (Γ : List OpenTheory.Theorem) (out : OpenTheory.Theorem) :
    Derivable (combine (ofWitness (HOLLight.ruleWitness p))
      (ofWitness (HOLLight.ruleWitness q)) id id) Γ out ↔
      Derivable (ofWitness (HOLLight.ruleWitness (fun s => p s ∨ q s))) Γ out := by
  let L := ofWitness (HOLLight.ruleWitness p)
  let R := ofWitness (HOLLight.ruleWitness q)
  let U := ofWitness (HOLLight.ruleWitness (fun s => p s ∨ q s))
  have theories (T : Set OpenTheory.Theorem) : Closed (combine L R id id) T ↔ Closed U T := by
    refine (combine_closed_iff (P := L) (Q := R) id id T).trans ?_
    change Closed L T ∧ Closed R T ↔ Closed U T
    rw [ofWitness_closed_iff, ofWitness_closed_iff, ofWitness_closed_iff]
    constructor
    · rintro ⟨hl,hr⟩ ps c rule ds
      exact ((holLight_union_rule p q ps c).mp rule).elim (fun h => hl ps c h ds) (fun h => hr ps c h ds)
    · intro h
      exact ⟨fun ps c l ds => h ps c ((holLight_union_rule p q ps c).mpr (.inl l)) ds,
        fun ps c r ds => h ps c ((holLight_union_rule p q ps c).mpr (.inr r)) ds⟩
  constructor
  · intro d
    exact ((theories _).mpr (derived_closed U Γ)).contains (fun _ m => Derivable.hyp m) d
  · intro d
    exact ((theories _).mp (derived_closed (combine L R id id) Γ)).contains (fun _ m => Derivable.hyp m) d


theorem megalodon (env : Megalodon.MathdataKernel.Environment)
    (j : Megalodon.BorrowedProofCursor.Judgment) :
    HasWalk (Megalodon.BudgetIndependent.interface env) j ↔
      ∃ fuel proof, Megalodon.MathdataKernel.inferProof env fuel j.context.typeDepth
        j.context.terms j.context.hypotheses proof = some j.proposition :=
  (ofWitness_accepts_iff _ _).trans (Megalodon.BudgetIndependent.original_iff _ _)

theorem micromath (axioms : List Micromath.Claim) (goal : Micromath.Claim) :
    HasWalk (Micromath.Checking.interface axioms) goal ↔
      Micromath.Derives (Micromath.Checking.basis axioms) goal :=
  (ofWitness_accepts_iff _ _).trans (Micromath.Checking.generic_derives_iff_source _ _)

/-- The selected assumptions of a walk can come from the *current* slots after any
finite successful instruction history. Old models extend through that history, and
the goal holds uniformly even on interpretations of symbols still unallocated. -/
theorem micromath_after_run {D : Type*} {s t : Micromath.InstructionSemantics.State}
    {base : Micromath.Assignment D} (v : Micromath.InstructionSemantics.Valid s base)
    (choices : Micromath.Symbol → Micromath.ModelExtension.BinaryOperation D)
    (ops : List Micromath.InstructionSemantics.Instruction)
    (run : ops.foldlM Micromath.InstructionSemantics.step s = some t)
    (slots : List Nat) (goal : Micromath.Claim)
    (walk : HasWalk (Micromath.Checking.interface (slots.map t.slot)) goal) :
    ∃ final : Micromath.Assignment D,
      Micromath.ModelExtension.AgreesThrough s.frontier base final ∧
      Micromath.ModelExtension.Forces t.frontier final goal := by
  obtain ⟨final,agrees,valid⟩ := Micromath.InstructionSemantics.run_extends choices ops v run
  refine ⟨final, agrees, Micromath.ModelExtension.derivation_forced _ _ valid.projections
    valid.allocated _ ?_ goal ((micromath _ goal).mp walk)⟩
  intro c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (show c ∈ slots.map t.slot from hc)
  exact valid.slots _ ⟨i,rfl⟩

end Mettapedia.Logic.TierZero.Adequacy.NativeRulePresentations

end
