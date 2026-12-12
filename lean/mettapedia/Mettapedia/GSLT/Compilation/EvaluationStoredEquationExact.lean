module

public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationLiveness

/-! # Exact source steps and finite runs with a fixed table of live equations -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredEquation
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine Root SourceStep)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication
open EvaluationMetagraphValues (tree)

variable {O : Type} [DecidableEq O] (m : Machine) (snap : Snapshot O m.language) (subject : O)

def Publishes (start final : Pattern × Store O) : Prop :=
  ∃ offer ∈ issue m snap start.2 subject start.1, commit? m snap start.2 subject start.1 offer (fun _ => true) = some final.2 ∧
    offer.result = final.1

theorem commit_at_iff (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : Engine.RelationEnv) (st : Store O) (whole result : Pattern) (p : Path)
    (held : snap.Held st) (live : subject ∈ st.live) (input : st.label subject = tree whole) (apart : ∀ i, snap.occurrence i ≠ subject) :
    PositionedEvaluation.sourceAt m.spec.declaration (Root env m.language m.spec) whole p result ↔
      ∃ offer out, offer.path = p ∧ offer.result = result ∧ commit? m snap st subject whole offer (fun _ => true) = some out := by
  constructor
  · intro step
    obtain ⟨i,r,used,path,found⟩ := (source_iff_use m ordinary fo env snap subject whole result p).mp step
    exact ⟨r,r.published st,path,found,(commit_iff_use m ordinary fo env snap st subject whole r _ _ held live input apart).mpr ⟨⟨i,used⟩,rfl,rfl⟩⟩
  · rintro ⟨r,out,rfl,rfl,committed⟩
    obtain ⟨⟨i,used⟩,_,_⟩ := (commit_iff_use m ordinary fo env snap st subject whole r _ _ held live input apart).mp committed
    exact used.source_step

theorem publish_agreement (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language) (env : Engine.RelationEnv)
    (st : Store O) (s t : Pattern) (held : snap.Held st) (live : subject ∈ st.live) (input : st.label subject = tree s)
    (apart : ∀ i, snap.occurrence i ≠ subject) :
    SourceStep env m.language m.spec s t ↔ ∃ out, Publishes m snap subject (s,st) (t,out) := by
  unfold SourceStep
  rw [←PositionedEvaluation.erase_path _ m.admitted.strategy.wellFormed]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨r,out,_,result,committed⟩ := (commit_at_iff m snap subject ordinary fo env st s t p held live input apart).mp h
    obtain ⟨u,_,_⟩ := (commit_iff_use m ordinary fo env snap st subject s r _ out held live input apart).mp committed
    exact ⟨out,r,(issued_all_iff m ordinary fo env snap st subject s r held live input apart).mpr u,committed,result⟩
  · rintro ⟨out,r,_,committed,rfl⟩
    exact ⟨r.path,(commit_at_iff m snap subject ordinary fo env st s r.result r.path held live input apart).mpr ⟨r,out,rfl,rfl,committed⟩⟩

theorem fixed_store (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language) (env : Engine.RelationEnv)
    {start final : Pattern × Store O} (h : Publishes m snap subject start final)
    (held : snap.Held start.2) (live : subject ∈ start.2.live) (input : start.2.label subject = tree start.1)
    (apart : ∀ i, snap.occurrence i ≠ subject) :
    snap.Held final.2 ∧ final.2.live = start.2.live ∧ final.2.label subject = tree final.1 ∧
      ∀ o, o ≠ subject → final.2.label o = start.2.label o := by
  obtain ⟨r,_,done_,result⟩ := h
  obtain ⟨⟨i,used⟩,_,after_⟩ := (commit_iff_use m ordinary fo env snap start.2 subject start.1 r _ final.2 held live input apart).mp done_
  rw [after_]
  have atSubject := used.geometry.2.1
  refine ⟨used.held_after held apart,rfl,?_,?_⟩
  · simp [Receipt.published,atSubject,result]
  · intro o other; simp [Receipt.published,atSubject,other]

theorem finite_runs (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language) (env : Engine.RelationEnv)
    {s t : Pattern} {st : Store O} (held : snap.Held st) (live : subject ∈ st.live) (input : st.label subject = tree s)
    (apart : ∀ i, snap.occurrence i ≠ subject) :
    Relation.ReflTransGen (SourceStep env m.language m.spec) s t ↔
      ∃ out, Relation.ReflTransGen (Publishes m snap subject) (s,st) (t,out) := by
  constructor
  · intro run
    have finish : ∃ out, Relation.ReflTransGen (Publishes m snap subject) (s,st) (t,out) ∧ snap.Held out ∧ subject ∈ out.live ∧ out.label subject = tree t := by
      induction run with
      | refl => exact ⟨st,.refl,held,live,input⟩
      | tail _ step ih =>
        obtain ⟨before,previous,catalog,data,repr⟩ := ih
        obtain ⟨after_,next⟩ := (publish_agreement m snap subject ordinary fo env _ _ _ catalog data repr apart).mp step
        obtain ⟨catalog',same,repr',_⟩ := fixed_store m snap subject ordinary fo env next catalog data repr apart
        exact ⟨after_,previous.tail next,catalog',same ▸ data,repr'⟩
    obtain ⟨out,path,_⟩ := finish; exact ⟨out,path⟩
  · rintro ⟨out,run⟩
    generalize dest : (t,out) = final at run
    revert dest
    have observed : Relation.ReflTransGen (SourceStep env m.language m.spec) s final.1 ∧ snap.Held final.2 ∧ subject ∈ final.2.live ∧ final.2.label subject = tree final.1 := by
      induction run with
      | refl => exact ⟨.refl,held,live,input⟩
      | @tail before after_ _ edge ih =>
        obtain ⟨previous,catalog,data,repr⟩ := ih
        obtain ⟨catalog',same,repr',_⟩ := fixed_store m snap subject ordinary fo env edge catalog data repr apart
        have source := (publish_agreement m snap subject ordinary fo env before.2 before.1 after_.1 catalog data repr apart).mpr ⟨after_.2,edge⟩
        exact ⟨previous.tail source,catalog',same ▸ data,repr'⟩
    rintro rfl; exact observed.1

#print axioms commit_at_iff
#print axioms finite_runs
end Mettapedia.GSLT.Compilation.EvaluationStoredEquation
