module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts.Specialization
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.DeterminedRewriting

/-!
# Schematic states read as bags with facts

A state with facts whose shared rows read as a bag steps, by the schematic step, exactly as the bag rewrites by
the variants of its program (`DRewrites` over `variants facts rules`):

* `readsBag_backward_schematic`: a schematic step from a state that represents a state reading as `bag` is a
  rewrite of `bag`, and its result represents a state reading as the rewritten bag;
* `readsBag_forward_schematic`: every rewrite of `bag` by a variant is a schematic step;
* `stuck_iff_schematic`: the schematic step is stuck exactly when the bag has no rewrite.

A read chosen as a fact is matched against an instance of the fact (`fact_instance`): the instance of the read
pattern under the rule's instantiation is the fact under the instantiation of its slot. The hypothesis is that
every variant is in the determined fragment: a fact's unknowns are determined by the tell that replaces its
read.

## The hypothesis `LeavesFacts` is needed

`Control.leavesFacts_needed`: one fact `$x` and one rule taking `$x`, at the core state with no rows. The
schematic step consumes the fact; the core step over the variants has no step. A take pattern that overlaps a
fact breaks the correspondence, so `LeavesFacts` is a condition of the theorem, not a convenience.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts

open Mettapedia.Logic.LP
open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled fire mem_fire)
open OneFrame (frames ext)
open NamesOnTheStep (Expr)
open Presentation.Schematic
open SchematicRows (Row Closure RowUse)
open LogicOverTheStep.StepSpan (Succ)

universe uO

variable {O : Type uO} [DecidableEq O] {n : ℕ} {facts : Fin n → Tm} {rules : List SRule}

/-! ## Reading represented states -/

/-- **A schematic step is a rewrite of the bag by a variant.** -/
theorem readsBag_backward_schematic (apart : ∀ r ∈ rules, LeavesFacts facts r)
    (fragment : ∀ v ∈ variants facts rules, RangeRestrictedDetermined v) {s : SState O}
    {t t' : SchematicRows.State (OneFrame.Terms Tm) (O ⊕ Fin n)} (represents : Represents facts s t)
    {bag : Multiset Expr} (reads : ReadsBag s bag)
    (stepped : Succ (schematicRowStep (O ⊕ Fin n) rules).toStep t t') :
    ∃ s' bag', DRewrites (variants facts rules) bag bag' ∧ ReadsBag s' bag' ∧ Represents facts s' t' := by
  obtain ⟨s', ⟨g, admitted, rfl⟩, represents'⟩ := zag apart represents stepped
  obtain ⟨bag', rewrites, reads'⟩ := readsBag_backward_determined reads g (fragment g.rule g.mem_ofList) admitted
  exact ⟨_, bag', rewrites, reads', represents'⟩

/-- **A rewrite of the bag by a variant is a schematic step.** -/
theorem readsBag_forward_schematic [Infinite O] (apart : ∀ r ∈ rules, LeavesFacts facts r)
    (fragment : ∀ v ∈ variants facts rules, RangeRestrictedDetermined v) {s : SState O}
    {t : SchematicRows.State (OneFrame.Terms Tm) (O ⊕ Fin n)} (represents : Represents facts s t)
    {bag bag' : Multiset Expr} (reads : ReadsBag s bag) (rewrites : DRewrites (variants facts rules) bag bag') :
    ∃ s' t', Succ (schematicRowStep (O ⊕ Fin n) rules).toStep t t' ∧ ReadsBag s' bag' ∧ Represents facts s' t' := by
  obtain ⟨g, admitted, reads'⟩ := readsBag_forward_determined fragment reads rewrites
  obtain ⟨t', stepped, represents'⟩ := zig apart represents ⟨g, admitted, rfl⟩
  exact ⟨_, t', stepped, reads', represents'⟩

/-- **The schematic step is stuck exactly when the bag has no rewrite by a variant.** -/
theorem stuck_iff_schematic [Infinite O] (apart : ∀ r ∈ rules, LeavesFacts facts r)
    (fragment : ∀ v ∈ variants facts rules, RangeRestrictedDetermined v) {s : SState O}
    {t : SchematicRows.State (OneFrame.Terms Tm) (O ⊕ Fin n)} (represents : Represents facts s t)
    {bag : Multiset Expr} (reads : ReadsBag s bag) :
    (∀ t', ¬ Succ (schematicRowStep (O ⊕ Fin n) rules).toStep t t') ↔
      ∀ bag', ¬ DRewrites (variants facts rules) bag bag' := by
  rw [terminal_iff apart represents]
  constructor
  · intro stuck bag' rewrites
    obtain ⟨g, admitted, -⟩ := readsBag_forward_determined fragment reads rewrites
    exact stuck _ ⟨g, admitted, rfl⟩
  · rintro none s' ⟨g, admitted, rfl⟩
    obtain ⟨bag', rewrites, -⟩ := readsBag_backward_determined reads g (fragment g.rule g.mem_ofList) admitted
    exact none bag' rewrites

/-! ## A read of a fact matches an instance of the fact -/

/-- Renaming by unknowns, then instantiating, is instantiating the composite. -/
theorem inst_rename (θ : ℕ → Expr) (f : ℕ → ℕ) :
    ∀ t : Tm, inst θ (Subst.applyTerm (σ := rowSig) (fun x => .var (f x)) t) = inst (θ ∘ f) t
  | .var _ => rfl
  | .const (.sym _) => rfl
  | .const (.name _) => rfl
  | .app .app ts => by
      show Expr.app _ _ = Expr.app _ _
      rw [inst_rename θ f (ts head), inst_rename θ f (ts tail)]
  | .app .code ts => by
      show Expr.code _ = Expr.code _
      rw [inst_rename θ f (ts body)]

/-- **A read chosen as a fact is an instance of the fact**: in a rewrite by a variant, the read pattern under the
rule's part of the instantiation is the fact under the part of its slot. -/
theorem fact_instance {r : SRule} {c : List (Option (Fin n))} {θ : ℕ → Expr}
    (tells : ∀ e ∈ (variant facts r c).body.tell, inst θ e.1 = inst θ e.2) :
    ∀ e ∈ factTells facts (width c) (r.body.read.map (own (width c)).applyTerm) c 0,
      ∃ q ∈ r.body.read, ∃ kl ∈ (chosen c).zipIdx,
        inst (fun x => θ (width c * x)) q = inst (fun x => θ (width c * x + (kl.2 + 1))) (facts kl.1) := by
  intro e inside
  have holds := tells e (List.mem_append_right _ inside)
  obtain ⟨first, kl, inJ, second⟩ := mem_factTells inside
  obtain ⟨q, inRead, same⟩ := List.mem_map.mp first
  refine ⟨q, inRead, kl, inJ, ?_⟩
  rw [← same, second] at holds
  have left := inst_rename θ (fun x => width c * x) q
  have right := inst_rename θ (fun x => width c * x + (kl.2 + 1)) (facts kl.1)
  exact left.symm.trans (holds.trans right)

/-! ## Control: a take that overlaps a fact -/

namespace Control

/-- One fact, the pattern `$x`. -/
def anyFact : Fin 1 → Tm := fun _ => .var 0

/-- One rule, taking `$x` and making nothing. -/
def takeAny : SRule := ⟨PUnit.unit, ⟨[.var 0], [], [], [], []⟩, []⟩

/-- The core state with no rows. -/
def empty : SState ℕ := ⟨PUnit.unit, [], ∅, fun _ => .var 0⟩

theorem takeAny_overlaps : ¬ LeavesFacts anyFact takeAny := fun leaves =>
  not_apart_self (.var 0) ((leaves 0).1 (.var 0) List.mem_cons_self)

/-- **The core step over the variants has no step at the empty state**: there is no row to take. -/
theorem core_stuck : ∀ s', ¬ Succ (schematicStep ℕ (variants anyFact [takeAny])).toStep empty s' := by
  rintro s' ⟨g, admitted, -⟩
  obtain ⟨-, ⟨-, -, takeLength, -⟩, enabled, -⟩ := (RuleSyntax.admits_iff g).mp admitted
  obtain ⟨r, member, c, length, origin⟩ := (mem_variants (facts := anyFact) (rules := [takeAny])).mp g.mem_ofList
  rw [List.mem_singleton.mp member] at length origin
  have takes : g.rule.body.take.length = 1 := by
    rw [← origin]
    rfl
  rw [takes] at takeLength
  obtain ⟨o, rest, split⟩ := List.exists_cons_of_length_eq_add_one takeLength.symm
  have inside : o ∈ g.selection.taken.toFinset := List.mem_toFinset.mpr (split ▸ List.mem_cons_self)
  exact Finset.notMem_empty o (enabled.taken_subset inside)

/-- The schematic firing that takes the fact. -/
def consume : SchematicRows.Firing (ℕ ⊕ Fin 1) E (program [takeAny]) (withFacts anyFact empty) where
  rule := SchematicRows.Rule.ofShared takeAny
  member := ⟨Program.mem_ofList.mpr (List.mem_singleton_self _), rfl⟩
  ext := PUnit.unit
  opening := own 2
  selection := ⟨[.inr 0], [], []⟩
  taken _ := useOf (slot 2 0) _
  read i := absurd i.2 (Nat.not_lt_zero _)
  seen := []

theorem consume_members :
    consume.scopeBag.members.map (fun m => (m.rule.terms, m.opening)) = [([.var 0], own 2), ([.var 0], slot 2 0)] :=
  rfl

theorem consume_fresh : consume.Fresh X := by
  intro b g'
  rw [realized_iff]
  intro hs lengths
  match hs, lengths with
  | [h₀, h₁], _ =>
      refine ⟨combine 2 h₀ [h₁], fun t mentioned => ?_, ?_⟩
      · exfalso
        rcases (scope_mentions_iff anyFact empty t).mp mentioned with known | known | ⟨o, present, -⟩
        · exact List.not_mem_nil known
        · exact List.not_mem_nil known
        · exact Finset.notMem_empty o present
      · refine .cons ?_ (.cons ?_ .nil)
        · intro t member
          rw [List.mem_singleton.mp member]
          show (combine 2 h₀ [h₁]).applyTerm ((own 2).applyTerm (.var 0)) = h₀.applyTerm (.var 0)
          rw [← Subst.applyTerm_comp, combine_comp_own (by omega)]
        · intro t member
          rw [List.mem_singleton.mp member]
          show (combine 2 h₀ [h₁]).applyTerm ((slot 2 0).applyTerm (.var 0)) = h₁.applyTerm (.var 0)
          rw [← Subst.applyTerm_comp, combine_comp_slot h₀ [h₁] (by simp) (by simp)]
          rfl

/-- **The schematic step consumes the fact.** -/
theorem consume_admitted : (schematicRowStep (ℕ ⊕ Fin 1) [takeAny]).Admits consume := by
  refine ⟨⟨consume_fresh, by simp [consume], by simp [consume], rfl, rfl, rfl, rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro selected member
    rcases List.mem_append.mp member with taken | read
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp taken
      exact wellFormed_label anyFact empty _
    · obtain ⟨i, -⟩ := List.mem_ofFn.mp read
      exact absurd i.2 (Nat.not_lt_zero _)
  · intro output inside
    exact absurd inside List.not_mem_nil
  · refine ⟨fun x inside => ?_, fun x inside => ?_, Finset.disjoint_left.mpr fun x _ two => ?_,
      Finset.disjoint_left.mpr fun x one _ => ?_, fun _ inside => absurd inside List.not_mem_nil⟩
    · simp only [Selection.commit, consume, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_singleton] at inside
      subst inside
      exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ 0)
    · simp [Selection.commit, consume] at inside
    · simp [Selection.commit, consume] at two
    · simp [Selection.commit, consume] at one
  · refine ⟨PUnit.unit, fun _ => .var 0, ?_⟩
    intro e inside
    change e ∈ _ ++ _ ++ _ ++ _ ++ _ at inside
    simp only [List.mem_append] at inside
    rcases inside with ((((known | uses) | taking) | reading) | telling)
    · exact absurd known List.not_mem_nil
    · obtain ⟨selected, member, inInfo⟩ := List.mem_flatMap.mp uses
      rcases List.mem_append.mp member with taken | read
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp taken
        have none : RowUse.information X (Subst.id rowSig) (consume.taken i) = [] :=
          information_useOf anyFact empty _ _ _
        change e ∈ RowUse.information X (Subst.id rowSig) (consume.taken i) at inInfo
        rw [none] at inInfo
        exact absurd inInfo List.not_mem_nil
      · obtain ⟨i, -⟩ := List.mem_ofFn.mp read
        exact absurd i.2 (Nat.not_lt_zero _)
    · have pairs : (List.map consume.opening.applyTerm consume.rule.basic.body.take).zip (consume.takenValues X) =
          ([(.var 0, .var 1)] : List (Tm × Tm)) := rfl
      change e ∈ (List.map consume.opening.applyTerm consume.rule.basic.body.take).zip (consume.takenValues X) at taking
      rw [pairs, List.mem_singleton] at taking
      subst taking
      rfl
    · simp [SchematicRows.Firing.readValues, SchematicRows.Firing.readUses, consume] at reading
    · simp [consume, takeAny, SchematicRows.Rule.ofShared, Frames.applyStore] at telling
  · intro b σ solved
    refine ⟨fun c inside => absurd inside List.not_mem_nil, fun q inside => ?_⟩
    simp [consume, takeAny, SchematicRows.Rule.ofShared] at inside

/-- **Without `LeavesFacts` the two steps are not stuck together**: the schematic step consumes the fact, the core
step over the variants has no step. -/
theorem leavesFacts_needed :
    ¬ ((∀ t', ¬ Succ (schematicRowStep (ℕ ⊕ Fin 1) [takeAny]).toStep (withFacts anyFact empty) t') ↔
      ∀ s', ¬ Succ (schematicStep ℕ (variants anyFact [takeAny])).toStep empty s') := by
  intro both
  exact both.mpr core_stuck _ ⟨consume, consume_admitted, rfl⟩

end Control

#print axioms readsBag_backward_schematic
#print axioms readsBag_forward_schematic
#print axioms stuck_iff_schematic
#print axioms fact_instance
#print axioms Control.core_stuck
#print axioms Control.consume_admitted
#print axioms Control.leavesFacts_needed

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts
