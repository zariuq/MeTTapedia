module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredExtensions

/-!
# The public premises of a Transform call

A compiled judgment may cite ordinary goals as well as equality goals
checking explicit substitutions or binder elimination. Read the ordered
ordinary goals back as patterns, retaining duplicates. Every omitted
citation must already have a proof in the program, independently of
any assumed ordinary goals.

At the level of one application this gives the precise source inference.
In particular the comparison continues to work for an unprovable premise,
where comparing only the two least closed answer sets would say nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredExtensions

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RuleSchema RuleSideCondition)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.LanguageDef (ValidatedCalculusLanguageDef)
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open RawPatterns
open IdentityPremises (Head arity lift lift_injective label label_surjective conditionPremise
  Readable inference readable_of_validated argumentsOf_assignmentOf)

abbrev CompiledJudgment := Judgment arity objectFrame
abbrev Citation := CompiledJudgment × Unit

def visible : Citation → Option Pattern
  | (⟨.judgment, Γ, a⟩, _) => some (writeJudgment noWritten ⟨(), Γ, a⟩)
  | (⟨.identity, _, _⟩, _) => none

def Reads (p : Program) (qs : List Citation) (xs : List Pattern) : Prop :=
  qs.filterMap visible = xs ∧
  ∀ q ∈ qs, visible q = none → (p.firings label).calls.leastModel q.1 q.2

/-- A call projected onto its public interface. -/
def Application (p : Program) (x : Pattern) (xs : List Pattern) : Prop :=
  ∃ j, objectJudgment? x = some j ∧
    ∃ c : p.Call label (lift j) (), Reads p c.choice.premises xs

def cite {F : Frame signature} (σ : Assignment F.arity objects)
    (j : Judgment arity F) : Citation :=
  (j.instantiate (G := objectFrame) σ, ())

private theorem cited {G : Program} {q : Judgment arity objectFrame}
    (i : G.Instance label q ()) :
    i.premises = (G.rule i.site).premises.map (cite i.assignment) := by
  obtain ⟨len, h⟩ := List.forall₂_iff_get.mp i.cites
  apply List.ext_getElem (by simp [len])
  intro n hn hm
  rw [List.getElem_map]
  exact Prod.ext (h n (len.symm ▸ hn) hn).symm rfl

private theorem hidden {formals : List (String × Nat)} {c : RuleSideCondition}
    {p : Judgment arity (formalFrame formals)}
    (found : conditionPremise formals c = some p) (σ : Assignment (formalArity formals) objects) :
    visible (cite σ p) = none := by
  cases c <;> unfold conditionPremise at found <;>
    (repeat' first | split at found | contradiction | injection found with h; subst p; rfl)

private theorem ordinary (G : Program) {F : Frame signature} (σ : Assignment F.arity objects)
    (ps : List (Judgment judgmentArity F)) (tail : List Citation) (xs : List Pattern)
    (silent : ∀ q ∈ tail, visible q = none) :
    Reads G ((ps.map lift).map (cite σ) ++ tail) xs ↔
      (ps.map fun p => writeJudgment noWritten (p.instantiate (G := objectFrame) σ)) = xs ∧
      ∀ q ∈ tail, (G.firings label).calls.leastModel q.1 q.2 := by
  have empty : tail.filterMap visible = [] := List.filterMap_eq_nil_iff.mpr silent
  have mapped : ((ps.map lift).map (cite σ)).filterMap visible =
      ps.map fun p => writeJudgment noWritten (p.instantiate (G := objectFrame) σ) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.filterMap_cons, ih]
      rfl
  unfold Reads
  rw [List.filterMap_append, mapped, empty, List.append_nil]
  apply and_congr_right
  intro _
  constructor
  · intro h q m
    exact h q (List.mem_append_right _ m) (silent q m)
  · intro h q m none
    rcases List.mem_append.mp m with before | after
    · obtain ⟨p, mem, rfl⟩ := List.mem_map.mp before
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp mem
      cases none
    · exact h q after

variable (D : ValidatedCalculusLanguageDef)

/-- The discharged citations of a compiled rule are exactly the checks
on the authored instance's arguments. -/
theorem reads_iff (r : RuleSchema) (h : Readable r)
    (σ : Assignment (formalArity r.metavariables) objects) (xs : List Pattern) :
    Reads (compile D) ((inference r h).premises.map (cite σ)) xs ↔
      ((readPremises r.metavariables r.premises).get h.premises).map
        (fun p => writeJudgment noWritten (p.instantiate (G := objectFrame) σ)) = xs ∧
      RuleSchema.sideConditionsHold r (argumentsOf _ σ) = true := by
  let tests := r.sideConditions.filterMap (conditionPremise r.metavariables)
  have hiddenTests : ∀ q ∈ tests.map (cite σ), visible q = none := by
    intro q m
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp m
    obtain ⟨c, _, found⟩ := List.mem_filterMap.mp hm
    exact hidden found σ
  unfold inference
  dsimp only
  rw [List.map_append, ordinary _ _ _ _ _ hiddenTests, List.forall_mem_map,
    ← IdentityPremises.tests_iff (readable_of_validated D) r h σ]
  exact and_congr_right (fun _ => forall_congr' fun p => forall_congr' fun _ =>
    (compile D).transform_iff_holds label label_surjective _ _)

/-- Projected calls and authored rules agree on the whole open inference,
even when some of its premises have no proof. -/
theorem application_iff_rule (x : Pattern) (ps : List Pattern) :
    Application (compile D) x ps ↔ (Extensions.theory D.val.rules).rule x ps := by
  constructor
  · rintro ⟨j, read, c, selected⟩
    obtain ⟨i, _, same⟩ := Presentation.instance_of_call c
    rw [← same, cited i] at selected
    have conclusion := i.concludes
    obtain ⟨site, σ, _, _, _⟩ := i
    cases site with
    | inr d =>
      exact absurd (congrArg Judgment.head conclusion) (show Head.identity ≠ Head.judgment by decide)
    | inl k =>
      let r := D.val.rules[k]
      have h : Readable r := readable_of_validated D _ (List.getElem_mem k.isLt)
      change Assignment (formalArity r.metavariables) objects at σ
      obtain ⟨order, sides⟩ := (reads_iff D r h σ ps).mp selected
      change lift ((Extensions.headOf r h.conclusion).instantiate (G := objectFrame) σ) = lift j at conclusion
      rw [← lift_injective conclusion] at read
      obtain ⟨pre, post⟩ := (Extensions.instance_iff r h.conclusion h.premises σ
        (args := argumentsOf _ σ) (fun _ _ => rfl)).mpr ⟨order, read⟩
      exact ⟨k, argumentsOf _ σ, argumentsValidAt_argumentsOf _ σ, sides, pre, post⟩
  · rintro ⟨k, args, valid, sides, premises, conclusion⟩
    let r := D.val.rules[k]
    let σ := assignmentOf r.metavariables args
    have h : Readable r := readable_of_validated D _ (List.getElem_mem k.isLt)
    let j := (Extensions.headOf r h.conclusion).instantiate (G := objectFrame) σ
    obtain ⟨order, read⟩ := (Extensions.instance_iff r h.conclusion h.premises σ
      (lookup_argumentsOf_assignmentOf _ valid)).mp ⟨premises, conclusion⟩
    let i : (compile D).Instance label (lift j) () :=
      { site := .inl k
        assignment := σ
        premises := (inference r h).premises.map (cite σ)
        concludes := rfl
        cites := List.forall₂_map_right_iff.mpr (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => rfl⟩) }
    obtain ⟨c, _, citations⟩ := Presentation.call_of_instance i
    refine ⟨j, read, c, ?_⟩
    rw [citations]
    exact (reads_iff D r h σ ps).mpr ⟨order, by rw [argumentsOf_assignmentOf h.distinct valid]; exact sides⟩

theorem application_iff (x : Pattern) (ps : List Pattern) :
    Application (compile D) x ps ↔ ∃ z, RuleApplication D z ps x :=
  (application_iff_rule D x ps).trans (Extensions.checker_rule_iff D x ps)

end Mettapedia.GSLT.Compilation.Correctness.AuthoredExtensions
