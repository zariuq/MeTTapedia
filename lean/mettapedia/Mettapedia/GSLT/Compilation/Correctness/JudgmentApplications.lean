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
  conditionPremise_holds_iff Readable inference readable_of_validated argumentsOf_assignmentOf)

abbrev Citation := Judgment arity objectFrame × Unit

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
  rw [List.map_append, ordinary _ _ _ _ _ hiddenTests, RuleSchema.sideConditionsHold, List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro tested c mem
    obtain ⟨p, found⟩ := Option.isSome_iff_exists.mp (h.conditions c mem)
    have inside : p ∈ tests := List.mem_filterMap.mpr ⟨c, mem, found⟩
    let q := cite (F := formalFrame r.metavariables) σ p
    have answer := tested q (List.mem_map_of_mem inside)
    have holds := ((compile D).transform_iff_holds label label_surjective q.1 q.2).mp answer
    exact (conditionPremise_holds_iff (readable_of_validated D) h.distinct found σ).mp holds
  · intro checks q m
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp m
    obtain ⟨c, mem, found⟩ := List.mem_filterMap.mp hm
    exact ((compile D).transform_iff_holds _ label_surjective _ _).mpr
      ((conditionPremise_holds_iff (readable_of_validated D) h.distinct found σ).mpr (checks c mem))

/-- A concrete call is the instance of a single source rule. -/
theorem application_iff (x : Pattern) (ps : List Pattern) :
    Application (compile D) x ps ↔ ∃ z, RuleApplication D z ps x := by
  constructor
  · rintro ⟨j, read, c, selected⟩
    obtain ⟨i, _, same⟩ := Presentation.instance_of_call c
    rw [← same, cited i] at selected
    have conclusion := i.concludes
    obtain ⟨site, σ, _, _, _⟩ := i
    cases site with
    | inr d =>
      have bad := congrArg Judgment.head conclusion
      change Head.identity = Head.judgment at bad
      cases bad
    | inl k =>
      let r := D.val.rules[k]
      have h : Readable r := readable_of_validated D _ (List.getElem_mem k.isLt)
      change Assignment (formalArity r.metavariables) objects at σ
      obtain ⟨order, sides⟩ := (reads_iff D r h σ ps).mp selected
      obtain ⟨term, found⟩ := Option.isSome_iff_exists.mp h.conclusion
      change lift (Judgment.instantiate (F := formalFrame r.metavariables) (G := objectFrame) σ
          (asJudgment ((translate (schemaFree r.metavariables) [] r.conclusion).get h.conclusion))) =
        lift j at conclusion
      rw [Option.get_of_eq_some h.conclusion found] at conclusion
      rw [← lift_injective conclusion] at read
      obtain ⟨value, read, equal⟩ := Option.map_eq_some_iff.mp read
      have value_eq : value = Mettapedia.OSLF.Binding.ContextualFamily.instantiate σ term := by
        change asJudgment value = asJudgment
          (Mettapedia.OSLF.Binding.ContextualFamily.instantiate σ term) at equal
        cases equal
        rfl
      have written := untranslate_translate noFree noWritten (fun _ _ _ none => by cases none) read
      rw [value_eq] at written
      have instantiated := instantiatesAt_written r.metavariables σ (Γ := [])
        (fun _ m => by cases m) found
      rw [written] at instantiated
      have premises := instantiatesList_writtenPremises r.metavariables σ
        (Option.some_get h.premises).symm
      rw [order] at premises
      exact ⟨⟨r.id,argumentsOf _ σ⟩, .intro r
        (lookupRule?_eq_some_of_mem D (List.getElem_mem k.isLt))
        (argumentsValidAt_argumentsOf _ σ) sides premises instantiated⟩
  · rintro ⟨z,r,lookup,valid,sides,premises,conclusion⟩
    have mem : r ∈ D.val.rules := List.mem_of_find?_eq_some lookup
    obtain ⟨n,inside,rfl⟩ := List.getElem_of_mem mem
    let k : Fin D.val.rules.length := ⟨n,inside⟩
    let r := D.val.rules[k]
    let σ := assignmentOf r.metavariables z.arguments
    have h : Readable r := readable_of_validated D _ (List.getElem_mem k.isLt)
    let term := (translate (schemaFree r.metavariables) [] r.conclusion).get h.conclusion
    let j := asJudgment (F := objectFrame)
      (Mettapedia.OSLF.Binding.ContextualFamily.instantiate σ term)
    have agree := lookup_argumentsOf_assignmentOf _ valid
    have written := written_eq_of_instantiates r.metavariables σ agree conclusion
      (Option.some_get h.conclusion).symm
    let i : (compile D).Instance label (lift j) () :=
      { site := .inl k
        assignment := σ
        premises := (inference r h).premises.map (cite σ)
        concludes := rfl
        cites := by
          apply List.forall₂_map_right_iff.mpr
          exact List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => rfl⟩ }
    obtain ⟨c, _, citations⟩ := Presentation.call_of_instance i
    refine ⟨j, ?_, c, ?_⟩
    · rw [← written]
      exact Extensions.objectJudgment?_write (Mettapedia.OSLF.Binding.ContextualFamily.instantiate σ term)
    · rw [citations]
      apply (reads_iff D r h σ ps).mpr
      exact ⟨writtenPremises_eq_of_instantiatesList _ σ agree premises (Option.some_get h.premises).symm,
        by rw [argumentsOf_assignmentOf h.distinct valid]; exact sides⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredExtensions
