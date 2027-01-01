module

public import Mettapedia.GSLT.Compilation.EvaluationSortedTraversal

/-! # Realization of the generated multi-sort evaluation machine

The focus sort is determined by the pending continuation. Each contraction
uses the compiled rule rows at that inner sort. Both source and target
keep the complete enclosing stack when control returns to a different sort.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule LanguageDef.Source Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep)
open Mettapedia.Machines.Refocusing (State Context Configuration)
open StrictExecution (Node Frames Sig Local stack initial Realization scanning_unique contract_guest)
open Administration

/-- Behaviour at the contraction head, independently of the schema
matcher used to establish it. Competing source and target rules are
quantified in the reference step on each side. -/
def ContractionLaw (m : Machine) (n : Layout) (target : LanguageDef.Source) (src dst : RelationEnv) : Prop :=
  ∀ g ∈ m.language.terms, g.label ∉ m.spec.values → ∀ fields k out,
    Step dst target (.apply (n.reduce g.category) [.apply g.label fields,k]) out ↔
      ∃ t, Step src m.language (.apply g.label fields) t ∧ out = .apply (n.eval g.category) [t,k]

theorem local_iff {m : Machine} {n : Layout} {l : LanguageDef.Source} {sort : String}
    (checked : TraversalLaws m n l sort) (finished : RootExecution.finishedChecked n l sort = true)
    (guestEnv targetEnv : RelationEnv) (contractions : ContractionLaw m n l guestEnv targetEnv) (node : Node m)
    (good : Typed m sort node) (out : Pattern) :
    Step targetEnv l (wire m n sort node) out ↔
      ∃ next, Local m guestEnv node next ∧ out = wire m n sort next := by
  cases node with
  | scanning s =>
    obtain ⟨next,tick,_,unique⟩ := search_of_traversal checked guestEnv targetEnv s good
    rw [unique]
    constructor
    · rintro rfl; exact ⟨next,tick,rfl⟩
    · rintro ⟨q,other,eq⟩; exact (scanning_unique other tick) ▸ eq
  | @ready i ctx r =>
    obtain ⟨g,mem,cat,xs,subject,_⟩ := BindingExecution.object_head (fun g mem _ => checked.head g mem) good.2
    have nonvalue := r.2.2
    rw [subject] at nonvalue
    have outside : g.label ∉ m.spec.values := of_decide_eq_false nonvalue
    have step := contractions g mem outside xs (stack m n sort ctx) out
    change Step targetEnv l (.apply (n.reduce (holeSort m sort ctx)) [r.1,stack m n sort ctx]) out ↔ _
    rw [subject,←cat,step]
    constructor
    · rintro ⟨u,takes,eq⟩
      rw [←subject] at takes
      exact ⟨.scanning (.eval u ctx),.contract ((contract_guest m guestEnv r u).mpr takes),by simpa only [wire,←cat] using eq⟩
    · rintro ⟨q,move,eq⟩
      cases move with
      | contract takes => exact ⟨_,subject ▸ (contract_guest m guestEnv r _).mp takes,by simpa only [wire,←cat] using eq⟩
  | done v =>
    constructor
    · rintro ⟨_,valid⟩
      cases valid with
      | rule found matched _ _ =>
        have cannot := List.all_eq_true.mp finished _ (List.mem_iff_getElem?.mpr ⟨_,found⟩)
        have could := possibleHead_of_matchRule (head := n.done_ sort) (xs := [v.1]) matched
        simp [could] at cannot
    · rintro ⟨q,move,_⟩; cases move

def realization_of_laws {m : Machine} {n target root} (checked : TraversalLaws m n target root)
    (finished : RootExecution.finishedChecked n target root = true)
    (env targetEnv : RelationEnv) (contractions : ContractionLaw m n target env targetEnv)
    (preserves : ∀ {s t : Pattern} {ty : String}, BindingExecution.Object m.language ty s →
      Step env m.language s t → BindingExecution.Object m.language ty t) :
    StrictExecution.Realization m n target root env targetEnv (rendering m n root) where
  Invariant := Typed m root
  scans := fun s good => by
    obtain ⟨q,tick,_,_⟩ := search_of_traversal checked env targetEnv s good
    exact ⟨q,tick⟩
  preserves := by
    intro p q good move
    cases move with
    | @search state cfg q tick represented =>
      obtain ⟨node,other,ok,_⟩ := search_of_traversal checked env targetEnv state good
      exact (scanning_unique other (Local.search tick represented)) ▸ ok
    | @contract i ctx r u takes =>
      exact ⟨good.1,preserves good.2 ((contract_guest m env r u).mp takes)⟩
    | halt v => exact good.2
  steps := local_iff checked finished env targetEnv contractions

/-- Only the sorts of actual heads need a guest certificate. The single
ordinary source read is shared by all these finite selections. -/
def guestChecks (m : Machine) (entry : ModuleProgram.Entry) (supply : List String) : Bool :=
  (m.language.terms.map GrammarRule.category).eraseDups.all (fun s =>
    Uniform.CompiledGSLT.checks entry.signatures entry.language.eraseBinderMetadata (.base s) supply)

/-- The production subject reduction argument comes from the independently
admitted guest at the specific sort of a runtime operand. -/
def realization {lib : ModuleProgram.Library} {source : LanguageDef.ModuleSource.Module}
    {supply : List String} {policy : LanguageDef.ModuleSource.ApplicationPolicy} {entry : ModuleProgram.Entry}
    (read : ModuleProgram.read lib source policy = .ok entry) {m : Machine}
    (same : entry.language.eraseBinderMetadata = m.language) (sorts : guestChecks m entry supply = true)
    {n target root} (checked : check m n target root = true) (env targetEnv : RelationEnv) (rows : entry.SortedRows env) :
    StrictExecution.Realization m n target root env targetEnv (rendering m n root) := by
  have contracts : ContractionLaw m n target env targetEnv := by
    intro g mem outside fields k out
    have row := checkedRow checked mem
    cases params : ordinaryParams g with
    | false => exact (outside (binding row params).2.1).elim
    | true => exact ScopedContraction.step_iff ((ordinary row params).2 outside) targetEnv env fields k out
  refine realization_of_laws (.of_check checked) (boundaries checked).2 env targetEnv contracts ?_
  intro s t ty well step
  obtain ⟨g,mem,cat,_⟩ := BindingExecution.object_head (fun g mem _ => ordinaryHead (checkedRow checked mem)) well
  have inSorts : ty ∈ (m.language.terms.map GrammarRule.category).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨g,mem,cat⟩)
  have accepts := List.all_eq_true.mp sorts ty inSorts
  obtain ⟨guest,compiled⟩ := (ModuleProgram.accepted_iff lib source (.base ty) supply policy).mpr ⟨entry,read,accepts⟩
  have sameEntry := Except.ok.inj (read.symm.trans ((ModuleProgram.compileAt_iff (policy := policy) ..).mp compiled).1)
  exact BindingExecution.preserves_of_guest compiled m (sameEntry ▸ same) env (sameEntry ▸ rows) well step

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution
