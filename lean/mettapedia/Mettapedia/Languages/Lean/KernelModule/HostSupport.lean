module

public import Mettapedia.Languages.Lean.KernelModule.CheckedCallRules
public import Mettapedia.Logic.FiniteHornClosureCharacterization
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite host evidence

The host describes a fixed environment. A computation can read a growing
portion of its declarations, equations and name dictionary. Each successful
answer has finite support in those reads. A later stage can supply a missing
declaration. Absence of the corresponding fact at an earlier stage carries
no evidence that the declaration is absent in the host.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule.HostSupport

open Mettapedia.Logic.LP (LPSignature Term Atom Subst)
open Mettapedia.Logic hiding Derives
open Mettapedia.Logic.FiniteHornClosureCharacterization (derivation_has_finite_support)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

section Calls

variable {ρ : LPSignature} {L : Type*} {M : L → ModuleRule ρ}
variable {R S : Set (Atom ρ)} {s t : Term ρ}

private def instanceOf (θ : Subst ρ) : Premise ρ → Premise ρ
  | .call c w => .call (θ.applyTerm c) (θ.applyTerm w)
  | .query a => .query (θ.applyAtom a)

/-- A rule instance has exactly the declared premises in their original order. -/
private def instances (M : L → ModuleRule ρ) (ps : List (Premise ρ)) (p : Premise ρ) : Prop :=
  ∃ l θ, ps = (M l).premises.map (instanceOf θ) ∧
    p = .call (θ.applyTerm (M l).lhs) (θ.applyTerm (M l).rhs)

private def valid (M : L → ModuleRule ρ) (R : Set (Atom ρ)) : Premise ρ → Prop
  | .call c w => Derives M R c w
  | .query a => a ∈ R

/-- Only host queries are initial judgments. Every call uses a rule. -/
private theorem closure_iff (M : L → ModuleRule ρ) (R : Set (Atom ρ)) (p : Premise ρ) :
    FinitaryClosure.close (instances M) (· ∈ Premise.query '' R) p ↔ valid M R p := by
  constructor
  · refine FinitaryClosure.close_le (instances M) (candidate := valid M R) ?_ ?_ p
    · rintro _ ⟨a, ha, rfl⟩
      exact ha
    · rintro _ _ ⟨l, θ, rfl, rfl⟩ children
      apply Derives.rule l θ
      · intro c w member
        exact children _ (List.mem_map_of_mem (f := instanceOf θ) member)
      · intro a member
        exact children _ (List.mem_map_of_mem (f := instanceOf θ) member)
  · cases p with
    | query a =>
      intro member
      exact FinitaryClosure.seeds_le_close _ _ _ ⟨a, member, rfl⟩
    | call c w =>
      intro derivation
      change Derives M R c w at derivation
      induction derivation with
      | rule l θ _ queries ih =>
        refine FinitaryClosure.close_closed _ _ _ _ ⟨l, θ, rfl, rfl⟩ ?_
        intro _ member
        obtain ⟨p, present, rfl⟩ := List.mem_map.mp member
        cases p with
        | call c w => exact ih c w present
        | query a =>
          exact FinitaryClosure.seeds_le_close _ _ _ ⟨_, queries a present, rfl⟩

theorem grow (included : R ⊆ S) (proof : Derives M R s t) : Derives M S s t := by
  induction proof with
  | rule l θ _ queries ih =>
    exact .rule l θ ih (fun a member => included (queries a member))

/-- The support theorem for finitary closure applies to the actual query
atoms in a derivation. No finiteness assumption on the host is required. -/
theorem finite_support (proof : Derives M R s t) :
    ∃ support : Set (Atom ρ), support.Finite ∧ support ⊆ R ∧ Derives M support s t := by
  have observed := (closure_iff M R (.call s t)).mpr proof
  obtain ⟨ps, earlier, supported⟩ := derivation_has_finite_support _ _ _ observed
  let support := {a : Atom ρ | Premise.query a ∈ ps}
  have injective : Function.Injective (@Premise.query ρ) := fun _ _ h => Premise.query.inj h
  refine ⟨support, Set.Finite.preimage injective.injOn ps.finite_toSet, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, same⟩ := earlier _ ha
    exact injective same ▸ hb
  · apply (closure_iff M support (.call s t)).mp
    refine FinitaryClosure.close_mono _ ?_ _ supported
    intro p member
    obtain ⟨a, _, rfl⟩ := earlier p member
    exact ⟨a, member, rfl⟩

theorem at_stage {ι : Type*} [Nonempty ι] {facts : ι → Set (Atom ρ)}
    (directed : Directed (· ⊆ ·) facts) :
    Derives M (⋃ i, facts i) s t ↔ ∃ i, Derives M (facts i) s t := by
  constructor
  · intro proof
    obtain ⟨support, finite, included, localProof⟩ := finite_support proof
    rw [← finite.coe_toFinset] at included
    obtain ⟨i, contains⟩ := directed.exists_mem_subset_of_finset_subset_biUnion included
    rw [finite.coe_toFinset] at contains
    exact ⟨i, grow contains localProof⟩
  · rintro ⟨i, proof⟩
    exact grow (Set.subset_iUnion facts i) proof

end Calls

open CheckedCalls (SourceFacts Observed ObservedComparison)
open Mettapedia.Languages.Lean.Spec (Expr LocalDecl)

variable {ι : Type*} [Nonempty ι] {facts : ι → SourceFacts} {h : Host}

/-- The exact head, arguments and result of a positive observation already
occur together at one stage. -/
theorem observed_at_stage (directed : Directed (· ⊆ ·) facts)
    {head : String} {args : List KVal} {answer : KVal} :
    Observed (⋃ i, facts i) head args answer ↔ ∃ i, Observed (facts i) head args answer := by
  constructor
  · rintro ⟨ts, w, proof, input, output⟩
    obtain ⟨i, atOne⟩ := (at_stage directed).mp proof
    exact ⟨i, ts, w, atOne, input, output⟩
  · rintro ⟨i, ts, w, proof, input, output⟩
    exact ⟨ts, w, (at_stage directed).mpr ⟨i, proof⟩, input, output⟩

/-- The same evidence still names the same setting, telescope, endpoints
and type. This is growth of the available facts about one fixed host. -/
theorem comparison_at_stage (directed : Directed (· ⊆ ·) facts)
    {K : Setting} {Γ : List LocalDecl} {x y A : Expr} :
    ObservedComparison (⋃ i, facts i) h K Γ x y A ↔
      ∃ i, ObservedComparison (facts i) h K Γ x y A := by
  constructor
  · rintro ⟨k, g, a, b, t, p, observed, rest⟩
    obtain ⟨i, earlier⟩ := (observed_at_stage directed).mp observed
    exact ⟨i, k, g, a, b, t, p, earlier, rest⟩
  · rintro ⟨i, k, g, a, b, t, p, observed, rest⟩
    exact ⟨k, g, a, b, t, p, (observed_at_stage directed).mpr ⟨i, observed⟩, rest⟩

omit [Nonempty ι] in
/-- Reading more true facts about the same host preserves the interpretation
used by the declaration and comparison soundness theorems. -/
theorem valid_union (checked : ∀ i, HostOK (hostRelations h) (facts i)) :
    HostOK (hostRelations h) (⋃ i, facts i) := by
  intro atom member
  obtain ⟨i, seen⟩ := Set.mem_iUnion.mp member
  exact checked i atom seen

/-- A host lookup yielding no value is a substantive assertion. A declared
name cannot receive that answer, even when its record has yet to be read. -/
theorem present_not_absent {code : KVal} {name definition}
    (read : Read.name h code = some name) (declared : h.env.lookup name = some definition) :
    ¬ HostRel.envConst h [code, .atom "opt.none"] := by
  intro absent
  have impossible := absent name read
  simp [Read.opt, declared] at impossible

#print axioms grow
#print axioms finite_support
#print axioms at_stage
#print axioms observed_at_stage
#print axioms comparison_at_stage
#print axioms valid_union
#print axioms present_not_absent

end Mettapedia.Languages.Lean.KernelModule.HostSupport
