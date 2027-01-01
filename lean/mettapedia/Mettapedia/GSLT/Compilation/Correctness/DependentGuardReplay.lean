module

public import Mettapedia.GSLT.Compilation.Correctness.DependentGuardEvidence

/-!
# Replaying the dependent arguments of a transformation

A declaration receives a finite supply of candidate answers, each with
its own proof. The ordinary transformation checker traverses the actual
collection and checks its member calls. Its complete execution records
the reads in order. A proof may be shared or cited repeatedly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open RelationReads (Use Supplied Available extend Executes reads)
open Hosting.Premises.ReturnReplay (Results)

variable {L : Language}

structure CitationFor (L : Language) where
  use : Use
  proof : Record L

variable (γ : Caller L)

def verified (c : CitationFor L) : Bool :=
  match request γ c.use with
  | none => false
  | some q => review L #[] q c.proof

theorem verified_iff (u : Use) :
    (∃ h, verified γ ⟨u,h⟩) ↔ enabled γ u := by
  have empty : Results.Valid (machine L) #[] := by
    intro i r v h
    simp at h
  unfold verified enabled
  cases h : request γ u with
  | none => simp [h]
  | some q => simp [h,review_iff L empty]

theorem supported (cs : List (CitationFor L)) (confirmed : cs.all (verified γ)) :
    ∀ u ∈ cs.map (·.use), enabled γ u := by
  intro u mem
  obtain ⟨c,used,rfl⟩ := List.mem_map.mp mem
  exact (verified_iff γ _).mp ⟨c.proof,List.all_eq_true.mp confirmed c used⟩

theorem provide (us : List Use) (good : ∀ u ∈ us, enabled γ u) :
    ∃ cs : List (CitationFor L), cs.map (·.use) = us ∧ cs.all (verified γ) := by
  induction us with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons u us ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp good
    obtain ⟨proof,checked⟩ := (verified_iff γ u).mpr head
    obtain ⟨cs,rfl,ready⟩ := ih tail
    exact ⟨⟨u,proof⟩ :: cs,rfl,by rw [List.all_cons,checked,ready];rfl⟩

variable (base : Engine.RelationEnv) (host : LanguageDef.Source)

def readStep (cs : List (CitationFor L)) (s : Pattern) (w : Witness) : Option Pattern := do
  guard (cs.all (verified γ))
  checkStep (extend base (cs.map (·.use))) host s w

theorem readStep_iff (cs : List (CitationFor L)) (s : Pattern) (w : Witness) (t : Pattern) :
    readStep γ base host cs s w = some t ↔
      cs.all (verified γ) ∧ StepValid (extend base (cs.map (·.use))) host s w t := by
  by_cases all : cs.all (verified γ)
  · simp only [readStep,all,guard,bind,true_and]
    exact checkStep_eq_some_iff _ _ _
  · simp [readStep,all]

theorem read_iff (s : Pattern) (w : Witness) (t : Pattern) :
    (∃ cs, readStep γ base host cs s w = some t) ↔
      Supplied base (enabled γ) host ⊥ s w t := by
  constructor
  · rintro ⟨cs,ok⟩
    obtain ⟨checked,fires⟩ := (readStep_iff ..).mp ok
    exact ⟨_,supported γ cs checked,stepValid_equational_of_presentation ⊥ w fires⟩
  · rintro ⟨us,allowed,step⟩
    obtain ⟨cs,rfl,verified⟩ := provide γ us allowed
    exact ⟨cs,(readStep_iff ..).mpr ⟨verified,
      stepValid_presentation_of_equational (fun _ _ => Iff.rfl) w step⟩⟩

/-- Only records from the supplied applications can justify a read
that is absent from the outer context. The same record may be the
witness at several distinct positions of the execution. -/
theorem every_citation {cs : List (CitationFor L)} {s t : Pattern} {w : Witness}
    (checked : readStep γ base host cs s w = some t) :
    ∃ trace, Executes ⊥ host (extend base (cs.map (·.use))) s w t trace ∧
      ∀ i : Fin (reads trace).length, let u := (reads trace).get i
        Available host base u ∨
          ∃ c ∈ cs, c.use = u ∧ ∃ q, request γ u = some q ∧ review L #[] q c.proof := by
  obtain ⟨all,valid⟩ := (readStep_iff ..).mp checked
  obtain ⟨trace,run⟩ := RelationReads.executes_iff.mpr
    (stepValid_equational_of_presentation ⊥ w valid)
  refine ⟨trace,run,?_⟩
  intro i
  have hit := RelationReads.used run _ (List.get_mem (reads trace) i)
  apply Or.imp_right _ ((RelationReads.extend_iff _ _).mp hit)
  intro given
  obtain ⟨c,mem,eq⟩ := List.mem_map.mp given
  have accepted := List.all_eq_true.mp all c mem
  refine ⟨c,mem,eq,?_⟩
  unfold verified at accepted
  split at accepted
  · contradiction
  · rename_i q asked
    exact ⟨q,eq ▸ asked,accepted⟩

theorem source_evidence {P : Package L} (literal : P.equality = ⊥)
    (s : Pattern) (w : Witness) (t : Pattern) :
    (∃ cs, readStep γ P.ambient P.host cs s w = some t) ↔
      ∃ c : Evidence P γ s t, c.witness = w := by
  rw [read_iff,evidence_iff,literal]

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards.read_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards.every_citation
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards.source_evidence
