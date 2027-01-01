module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedReplyNames
public import Mettapedia.GSLT.Compilation.Correctness.SharedJudgmentExecution

/-!
# Projection of a firing supplied by dependent judgments

A proof checks the relation and its entire result at the caller's
context. A lookup address may vary by α without changing that judgment.
The compilation below projects the selected rules only after reading
their operands. The proof tree keeps every site and its premise order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ModuleGrammar (Files Reader)
open RelationReads (Use Supplied Stable)
open BinderProjection (witness Independent observations)
open AuthoredStages.RuleObservations (positions sequence)

namespace BinderProjection

mutual
theorem positions_witness (d : Witness) : positions (witness d) = positions d := by
  cases d with
  | base => simp only [witness,positions]
  | premiseStep w _ _ _ => rw [witness,positions,positions,positions_witness w]
  | rule _ _ ds | forAll ds => simp only [witness,positions,sequence_witness ds]
termination_by structural d

theorem sequence_witness (ds : List Witness) : sequence (ds.map witness) = sequence ds := by
  cases ds with
  | nil => rfl
  | cons d more => simp only [List.map_cons,AuthoredStages.RuleObservations.sequence,positions_witness d,sequence_witness more]
termination_by structural ds
end

mutual
theorem renumber (f : Nat → Nat) (d : Witness) :
    witness (d.mapRules f) = (witness d).mapRules f := by
  cases d with
  | base => simp only [witness,Witness.mapRules]
  | premiseStep w _ _ _ => simp only [Witness.mapRules,witness,renumber f w]
  | rule _ _ ds | forAll ds => simp only [Witness.mapRules,witness,renumberList f ds]
termination_by structural d

theorem renumberList (f : Nat → Nat) (ds : List Witness) :
    (Witness.mapRulesList f ds).map witness = Witness.mapRulesList f (ds.map witness) := by
  cases ds with
  | nil => rfl
  | cons d more => simp only [Witness.mapRulesList,List.map_cons,renumber f d,renumberList f more]
termination_by structural ds
end

end BinderProjection

namespace SharedJudgments.Reading

variable {files : Files Atom} (r : Reading files) (γ : r.Caller)

/-- The caller's hypotheses and the operands of the conclusion remain
fixed. Only the spelling of the request used to find the proof changes. -/
theorem request_at_names {x y : Use} (h : x.SameQuery y) :
    r.request γ x = r.request γ y := by
  simp only [request,DependentJudgments.Guards.request,h.1,h.2.2]

theorem stable : Stable (r.grant γ) := by
  rintro x y same ⟨q,read,given⟩
  exact ⟨q,(r.request_at_names γ same).symm.trans read,given⟩

variable {r γ} (v : r.Supply γ) (env : Engine.RelationEnv)

def Supply.cites (u : Use) := ∃ c ∈ v.answers, c.use.SameQuery u

theorem Supply.stable : Stable v.cites := by
  rintro x y ⟨r,q,t⟩ ⟨c,m,h,k,a⟩
  exact ⟨c,m,h.trans r,k.trans q,a.trans t⟩

theorem Supply.citation {u : Use} (m : v.cites u) :
    ∃ c ∈ v.answers, c.use.SameQuery u ∧ ∃ q, r.request γ u = some q ∧ r.check q c.proof := by
  obtain ⟨c,hit,e⟩ := m
  have yes := List.all_eq_true.mp v.approved c hit
  refine ⟨c,hit,e,?_⟩
  rw [← r.request_at_names γ e]
  unfold SharedJudgments.Reading.approved DependentJudgments.Guards.verified at yes
  split at yes
  · contradiction
  · exact ⟨_,by assumption,yes⟩

theorem Supply.admits {l : LanguageDef.Source} {s t : Pattern} {d : Witness}
    (seen : checkStep (v.provider env) l s d = some t) : Supplied env v.cites l ⊥ s d t := by
  have step := (checkStep_eq_some_iff ..).mp seen
  refine ⟨v.answers.map (·.use),?_,?_⟩
  case refine_2 => exact stepValid_equational_of_presentation ⊥ d step
  intro u mem
  obtain ⟨c,hit,rfl⟩ := List.mem_map.mp mem
  exact ⟨c,hit,rfl,rfl,rfl⟩

variable (l : LanguageDef.Source) (select : Nat → Bool)

/-- Consult the proof records of this caller, allowing precisely the
moves of a request by α. The actual calls run on the compiled rules. -/
def Supply.fires (s : Pattern) (w : Witness) (t : Pattern) :=
  ∃ rows, (∀ u ∈ rows, v.cites u) ∧
    ScopedContexts.fires .presentation select
      (ScopedContexts.compile (RelationReads.extend env rows) l) s w t

theorem Supply.fires_iff (s : Pattern) (w : Witness) (t : Pattern) :
    v.fires env l select s w t ↔ Supplied env v.cites l ⊥ s w t := by
  unfold Supply.fires Supplied
  apply exists_congr
  intro rows
  rw [ScopedContexts.fires_iff]
  exact and_congr Iff.rfl ⟨stepValid_equational_of_presentation ⊥ w,
    stepValid_presentation_of_equational (fun _ _ => Iff.rfl) w⟩

theorem Supply.project (service : Independent env) {s u : Pattern} (same : s.AlphaEquiv u) :
    observations (Supplied env v.cites l ⊥ s) =
      observations (v.fires env (CoreReduction.comparison l) select u) := by
  have acts : l.rewrites.map BinderProjection.rule =
      (CoreReduction.comparison l).rewrites.map BinderProjection.rule := by
    simp only [CoreReduction.comparison,List.map_map,Function.comp_def,BinderProjection.declaration]
  rw [RelationReads.named_observations service v.stable acts same]
  apply congrArg observations
  funext w t
  exact propext (v.fires_iff ..).symm

variable {l : LanguageDef.Source} {s : Pattern} {a b : DependentJudgments.Term γ.depth}
  {q : r.Boundary γ a b} {domain : DependentJudgments.Objects.Domain}

namespace ObjectProgram

variable (p : r.ObjectProgram)

/-- Resolve the ordered applications first. Projection acts on the
chosen declarations without identifying their different occurrences. -/
def displayed (vs : List p.Visit) : LanguageDef.Source :=
  {p.signature with rewrites := vs.map p.sites.rule}

theorem Event.named (service : Independent env) (z : p.Event q env domain v s) :
    ∃ vs : List p.Visit, ∃ d t,
      vs.map ResolvedCollections.Visit.offer = z.data ∧
      v.fires env (CoreReduction.comparison (p.displayed vs)) select
        s.eraseBinderMetadata d t ∧
      (positions d).mapM (fun i => vs[i]?) = some vs ∧
      witness (d.mapRules (TypedFirings.origin p.sites vs)) = witness z.proof ∧
      t.AlphaEquiv z.target := by
  obtain ⟨vs,r,seen,step,fromSource,order⟩ := Event.replayed p q env domain v z
  have same : s.AlphaEquiv s.eraseBinderMetadata :=
    (Pattern.eraseBinderMetadata_idempotent s).symm
  have fires : (witness r,z.target.eraseBinderMetadata) ∈
      observations (Supplied env v.cites (p.displayed vs) ⊥ s) :=
    ⟨r,z.target,v.admits env step,rfl⟩
  rw [v.project env _ select service same] at fires
  obtain ⟨d,t,offered,e⟩ := fires
  obtain ⟨derivation,result⟩ := Prod.mk.inj e
  refine ⟨vs,d,t,seen,offered,?_,?_,result⟩
  · rw [← BinderProjection.positions_witness d,derivation,BinderProjection.positions_witness]
    exact order
  · rw [← fromSource,BinderProjection.renumber,derivation,BinderProjection.renumber]

#print axioms request_at_names
#print axioms Supply.citation
#print axioms Supply.project
#print axioms Event.named

end ObjectProgram

end SharedJudgments.Reading

end Mettapedia.GSLT.Compilation.Correctness
