module

public import Mettapedia.GSLT.Compilation.Correctness.DependentGuardCalls

/-!
# Every used tuple has its own citation

Only reads made by the selected execution occur in the returned proof.
A single available tuple can justify several reads. Its proof then
occurs at each corresponding position of the premise list. Either
occurrence may independently use a different inference.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open RelationReads (Use Supplied Available)
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)

variable {L : Language} {P : Package L} {γ : Caller L} {s t : Pattern}

abbrev Proof (P : Package L) (q : Query L) := Derivation (rules P).signature q

structure Evidence (P : Package L) (γ : Caller L) (s t : Pattern) where
  run : (rules P).Run γ s t
  wiring : (rules P).Wiring γ run.inputs
  children : ∀ i : Fin wiring.ports.length, Proof P (wiring.ports.get i)

namespace Evidence

def witness (c : Evidence P γ s t) := Witness.rule c.run.index c.run.assignment c.run.children

def derivation (c : Evidence P γ s t) : Proof P (.step γ s t) :=
  .node (JudgmentConditions.Rules.Rule.move c.run c.wiring) c.children

def tree (c : Evidence P γ s t) :=
  JudgmentCalls.emit (rules P).layout c.derivation

theorem delivered (c : Evidence P γ s t) :
    JudgmentCalls.returns (rules P).layout (.step γ s t) c.tree :=
  ((rules P).replay_iff _ _).mpr ⟨c.derivation,rfl,
    fun _ e => JudgmentCalls.emit_injective (rules P).layout e⟩

theorem exact (c : Evidence P γ s t) :
    c.tree = .node (.step γ s t) (JudgmentConditions.Rules.Rule.move c.run c.wiring)
      (List.ofFn fun i => JudgmentCalls.emit (rules P).layout (c.children i)) := rfl

theorem every_port {inputs : List Use} (wire : (rules P).Wiring γ inputs)
    (internal : ∀ u ∈ inputs, ¬Available P.host P.ambient u) :
    List.Forall₂ (fun u q => ∃ j, request γ u = some j ∧ q = .prove j)
      inputs wire.ports := by
  induction wire with
  | nil => exact .nil
  | ambient found _ _ => exact False.elim (internal _ List.mem_cons_self found)
  | ask j requested _ ih =>
    exact .cons ⟨j,requested,rfl⟩ (ih fun u mem => internal u (List.mem_cons_of_mem _ mem))

/-- The order here is execution order, including all occurrences of
equal members of a bag. A set supplies its own canonical traversal. -/
theorem citation_count (c : Evidence P γ s t)
    (internal : ∀ u ∈ c.run.inputs, ¬Available P.host P.ambient u) :
    c.wiring.ports.length = (RelationReads.reads c.run.history).length := by
  rw [c.run.exactReads]
  exact (every_port c.wiring internal).length_eq.symm

theorem supplied (c : Evidence P γ s t) :
    Supplied P.ambient (enabled γ) P.host P.equality s c.witness t := by
  apply RelationReads.supplied_iff.mpr
  refine ⟨_,_,c.run.executes,?_⟩
  change ∀ u ∈ RelationReads.reads c.run.history, Available P.host P.ambient u ∨ enabled γ u
  rw [c.run.exactReads]
  have available : ∀ q ∈ c.wiring.ports, meaning P q := by
    intro q mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact ((rules P).derivation_iff _).mpr ⟨c.children i⟩ _ (closed P)
  exact (JudgmentConditions.Rules.wiring_iff (R := rules P) (γ := γ) (meaning P) _).mp
    ⟨c.wiring,available⟩

end Evidence

theorem evidence_iff {w : Witness} :
    (∃ c : Evidence P γ s t, c.witness = w) ↔
      Supplied P.ambient (enabled γ) P.host P.equality s w t := by
  constructor
  · rintro ⟨c,rfl⟩
    exact c.supplied
  · intro step
    obtain ⟨env,trace,run,good⟩ := RelationReads.supplied_iff.mp step
    have valid := (RelationReads.executes_iff (T := P.equality)
      (l := P.host) (env := env) (s := s) (w := w) (t := t)).mp ⟨_,run⟩
    cases valid with
    | @equationalRule _ _ _ index _ assignment _ children _ _ _ _ =>
      obtain ⟨other,replayed,exactReads⟩ := RelationReads.restrict run
      let issued : (rules P).Run γ s t :=
        ⟨index,assignment,children,RelationReads.reads trace,other,replayed,exactReads⟩
      obtain ⟨wire,typed⟩ := (JudgmentConditions.Rules.wiring_iff (R := rules P) (γ := γ)
        (meaning P) issued.inputs).mpr good
      have each (q : Query L) (seen : q ∈ wire.ports) : Nonempty (Proof P q) := by
        apply ((rules P).derivation_iff q).mp
        cases q with
        | prove j => exact (judgment P j).mpr (typed _ seen)
        | step δ x y => exact (movement P δ x y).mpr (typed _ seen)
      exact ⟨⟨issued,wire,fun i => Classical.choice (each _ (List.get_mem wire.ports i))⟩,rfl⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards.evidence_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards.Evidence.delivered
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards.Evidence.citation_count
