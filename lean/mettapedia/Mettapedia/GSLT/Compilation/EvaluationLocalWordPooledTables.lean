module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordScopeTermination
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordGuestReadback

/-! # Finite shared beta tables

A stage belongs to the table of one originating root. An answer read
alongside it may have come from another root. Such an answer still proves
the same Horn premise, so advancing the stage stays inside the first
root's table. Compact register tuples are images of those full stages.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.PooledTables
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax RuleSyntax.Machines RuleSyntax.Presentation.Schematic
open Uniform.DemandTransformation
open Hosting.Premises.Tabling
open Hosting.Premises.DescentCheck.Controls (noConditions noConditions_finite)
open DemandFrameCompression (convert compactTemplate)
open RuleSyntax.ComputedConditions (RuleWithCondition)

def Pool (n : Beta.Names) (inputs : Set Expr) (value : Expr) :=
  ∃ x ∈ inputs, value ∈ tables noConditions (Guest.program n) [Guest.relation] [] x

def Packed (n : Beta.Names) (inputs : Set Expr) (v : Expr) :=
  Pool n inputs (convert (Guest.program n) true false v) ∧ v = convert (Guest.program n) false true (convert (Guest.program n) true false v)

theorem finite {s inputs} (finiteInputs : inputs.Finite) : {v | Packed (SestoftAgreement.names s) inputs v}.Finite := by
  let n := SestoftAgreement.names s
  have within : {v | Pool n inputs v}.Finite := by
    refine (finiteInputs.biUnion (fun x _ => (tables_finite_iff x).mpr (ScopeTermination.finite_tables s noConditions noConditions_finite x))).subset ?_
    rintro a ⟨x,mem,listed⟩; exact Set.mem_biUnion mem listed
  refine (within.image (convert (Guest.program n) false true)).subset ?_
  rintro a ⟨listed,back⟩; exact ⟨_,listed,back.symm⟩

theorem seeded {n inputs x} (inside : x ∈ inputs) : Packed n inputs (demand Guest.relation x) :=
  ⟨⟨x,inside,demand_mem_tables (Called.seed List.mem_cons_self)⟩,rfl⟩

private def askOnly : Goal → Bool | .ask .. => true | .query .. => false

private theorem no_query {n c cond} (member : c ∈ Guest.program n) (where_ : Goal.query cond ∈ c.body) : False := by
  obtain rfl | library := List.mem_cons.mp member
  · simp [Guest.clause] at where_
  · have all := List.all_eq_true.mp (show Uniform.ScopeClauses.scopeClauses.all (fun c => c.body.all askOnly) = true by decide) _ library
    have impossible := List.all_eq_true.mp all _ where_; contradiction

private theorem step {n inputs r} (member : r ∈ demandRules (Guest.program n)) (θ : Nat → Expr)
    (reads : ∀ t ∈ r.rule.body.read, Pool n inputs (inst θ t)) :
    ∀ q ∈ r.rule.body.produce, Pool n inputs (inst θ q) := by
  obtain ⟨index,c,found,isRule | isRule | ⟨passed,goal,goalFound,inGoal⟩⟩ := mem_demandRules member
  · rw [isRule] at reads ⊢
    obtain ⟨root,inRoot,local_⟩ := reads (demandRow c.relation c.input) List.mem_cons_self
    rw [inst_demandRow] at local_
    intro z inside; obtain rfl := List.mem_singleton.mp inside
    exact ⟨root,inRoot,by rw [inst_supplementaryRow]; exact instance_mem_tables found (Nat.zero_le _) (Or.inr (called_of_tables local_)) (by simp)⟩
  · rw [isRule] at reads ⊢
    obtain ⟨root,inRoot,local_⟩ := reads (supplementaryRow index c.body.length (valuesTerm (boundAt c c.body.length))) List.mem_cons_self
    rw [inst_supplementaryRow] at local_
    obtain ⟨_,rooted,goals⟩ := instance_of_tables found local_
    intro z inside; obtain rfl := List.mem_singleton.mp inside
    exact ⟨root,inRoot,by rw [inst_answerRow]; exact answer_mem_tables found rooted (fun g h => goals g (by simpa using h))⟩
  · have within := (List.getElem?_eq_some_iff.mp goalFound).1
    cases goal with
    | query cond => exact False.elim (no_query (List.mem_of_getElem? found) (List.mem_of_getElem? goalFound))
    | ask rel src dst =>
      simp only [goalRules,List.mem_cons,List.not_mem_nil,or_false] at inGoal
      rcases inGoal with isRule | isRule
      · rw [isRule] at reads ⊢
        obtain ⟨root,inRoot,local_⟩ := reads (supplementaryRow index passed (valuesTerm (boundAt c passed))) List.mem_cons_self
        rw [inst_supplementaryRow] at local_
        obtain ⟨_,rooted,before⟩ := instance_of_tables found local_
        intro z inside; obtain rfl := List.mem_singleton.mp inside
        exact ⟨root,inRoot,by rw [inst_demandRow]; exact demand_mem_tables (Called.ask found rooted goalFound before)⟩
      · rw [isRule] at reads ⊢
        obtain ⟨root,inRoot,local_⟩ := reads (supplementaryRow index passed (valuesTerm (boundAt c passed))) List.mem_cons_self
        rw [inst_supplementaryRow] at local_
        obtain ⟨_,rooted,before⟩ := instance_of_tables found local_
        obtain ⟨_,_,other⟩ := reads (answerRow rel src dst) (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [inst_answerRow] at other
        have here : goalHolds noConditions (Derives noConditions (Guest.program n)) θ (.ask rel src dst) := answer_of_tables other
        intro z inside; obtain rfl := List.mem_singleton.mp inside
        exact ⟨root,inRoot,by rw [inst_supplementaryRow]; exact instance_mem_tables found within rooted (passed_succ goalFound before here)⟩

theorem preserves {n rows tab inputs} (ok : Guest.Readback.check n rows = true) (parsed : Guest.Readback.read n rows = some tab)
    (f : Guest.Readback.Firing tab) (ready : ∀ v ∈ f.read, Packed n inputs v) :
    ∀ v ∈ f.write, Packed n inputs v := by
  obtain ⟨a,member,θ,eq⟩ := (Guest.Readback.instances ok parsed _).mp f.instanceOf
  obtain ⟨r,rule,rfl⟩ := List.mem_map.mp member
  obtain ⟨reads,writes⟩ := Prod.mk.inj eq
  let wire := fun t => inst θ (compactTemplate (Guest.program n) t)
  change (r.rule.body.read.map (compactTemplate (Guest.program n))).map (inst θ) = f.read at reads
  change (r.rule.body.produce.map (compactTemplate (Guest.program n))).map (inst θ) = f.write at writes
  have take (t) (used : t ∈ r.rule.body.read) : Pool n inputs (inst θ t) := by
    have h := (ready _ (reads ▸ List.mem_map_of_mem (List.mem_map_of_mem used))).1
    rwa [(DemandFrameCompression.port_images rule (List.mem_append_left _ used) θ).2] at h
  intro v h
  rw [←writes,List.map_map] at h
  obtain ⟨t,used,rfl⟩ := List.mem_map.mp h
  have ⟨out,back⟩ := DemandFrameCompression.port_images rule (List.mem_append_right _ used) θ
  change Pool n inputs (convert (Guest.program n) true false (wire t)) ∧ wire t = convert (Guest.program n) false true (convert (Guest.program n) true false (wire t))
  rw [show convert (Guest.program n) true false (wire t) = inst θ t from back]
  exact ⟨step rule θ take t used,out.symm⟩

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.PooledTables
